import Nghttp2.Code.lib.«nghttp2_hd.c»
import Nghttp2.Proof.Inferred.LibHd
import SepLogic.PCM.AutoSegment
import SepLogic.PCM.Handed

/-!
# `lib/nghttp2_hd.c`: bodies that call functions

`hd_context_free`, `hd_deflate_decide_indexing`, `hd_inflate_keep_free`, `memeq`, `name_eq`,
`nghttp2_hd_decode_length`, `nghttp2_hd_deflate_free`,
`nghttp2_hd_deflate_get_num_table_entries`, `nghttp2_hd_deflate_get_table_entry`,
`nghttp2_hd_deflate_hd`, `nghttp2_hd_deflate_hd_vec`, `nghttp2_hd_deflate_init`,
`nghttp2_hd_deflate_new`, `nghttp2_hd_emit_indname_block`, `nghttp2_hd_emit_newname_block`,
`nghttp2_hd_emit_table_size`, `nghttp2_hd_entry_free`, `nghttp2_hd_inflate_change_table_size`,
`nghttp2_hd_inflate_end_headers`, `nghttp2_hd_inflate_free`,
`nghttp2_hd_inflate_get_num_table_entries`, `nghttp2_hd_inflate_get_table_entry`,
`nghttp2_hd_inflate_hd`, `nghttp2_hd_inflate_hd2`, `nghttp2_hd_inflate_new`, `value_eq`.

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

namespace Nghttp2.Proof.Inferred2.LibHd

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `hd_context_free`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `hd_ringbuf_free`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def hd_context_free_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Nghttp2.Lib.Hd.hdTU_fn_hd_context_free.params.map (·.ty)
  retTy := Nghttp2.Lib.Hd.hdTU_fn_hd_context_free.retTy
  ghost := BlockId × Nat × Frac × Val × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 32 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 32) g.2.2.1 (.ptr (.typedef "nghttp2_mem" (.anonStruct [("mem_user_data", (.ptr .void)), ("malloc", (.typedef "nghttp2_malloc" (.fnPtr (.ptr .void) [(.typedef "size_t" (.int .u64)), (.ptr .void)] false))), ("free", (.typedef "nghttp2_free" (.fnPtr .void [(.ptr .void), (.ptr .void)] false))), ("calloc", (.typedef "nghttp2_calloc" (.fnPtr (.ptr .void) [(.typedef "size_t" (.int .u64)), (.typedef "size_t" (.int .u64)), (.ptr .void)] false))), ("realloc", (.typedef "nghttp2_realloc" (.fnPtr (.ptr .void) [(.ptr .void), (.typedef "size_t" (.int .u64)), (.ptr .void)] false)))]))) g.2.2.2.1 ∗
    P0 g.2.2.2.2 [Val.ptr g.1   (Int64.ofInt    (↑(g.2.1 +       memberBit 0         (if           (CTy.typedef "nghttp2_hd_ringbuf"               (CTy.anonStruct                [("buffer", (CTy.typedef "nghttp2_hd_entry" (CTy.structTy "nghttp2_hd_entry")).ptr.ptr),                 ("mask", CTy.typedef "size_t" (CTy.int IntKind.u64)),                 ("first", CTy.typedef "size_t" (CTy.int IntKind.u64)),                 ("len", CTy.typedef "size_t" (CTy.int IntKind.u64))])).bitWidth?.isSome =            true then          max 1           (alignofTy tags            (CTy.typedef "nghttp2_hd_ringbuf"             (CTy.anonStruct              [("buffer", (CTy.typedef "nghttp2_hd_entry" (CTy.structTy "nghttp2_hd_entry")).ptr.ptr),               ("mask", CTy.typedef "size_t" (CTy.int IntKind.u64)),               ("first", CTy.typedef "size_t" (CTy.int IntKind.u64)),               ("len", CTy.typedef "size_t" (CTy.int IntKind.u64))])))         else          sizeofTy tags           (CTy.typedef "nghttp2_hd_ringbuf"            (CTy.anonStruct             [("buffer", (CTy.typedef "nghttp2_hd_entry" (CTy.structTy "nghttp2_hd_entry")).ptr.ptr),              ("mask", CTy.typedef "size_t" (CTy.int IntKind.u64)),              ("first", CTy.typedef "size_t" (CTy.int IntKind.u64)),              ("len", CTy.typedef "size_t" (CTy.int IntKind.u64))])))         (max 1          (alignofTy tags           (CTy.typedef "nghttp2_hd_ringbuf"            (CTy.anonStruct             [("buffer", (CTy.typedef "nghttp2_hd_entry" (CTy.structTy "nghttp2_hd_entry")).ptr.ptr),              ("mask", CTy.typedef "size_t" (CTy.int IntKind.u64)),              ("first", CTy.typedef "size_t" (CTy.int IntKind.u64)),              ("len", CTy.typedef "size_t" (CTy.int IntKind.u64))]))))         (CTy.typedef "nghttp2_hd_ringbuf"           (CTy.anonStruct            [("buffer", (CTy.typedef "nghttp2_hd_entry" (CTy.structTy "nghttp2_hd_entry")).ptr.ptr),             ("mask", CTy.typedef "size_t" (CTy.int IntKind.u64)),             ("first", CTy.typedef "size_t" (CTy.int IntKind.u64)),             ("len", CTy.typedef "size_t" (CTy.int IntKind.u64))])).bitWidth? /        8) :     Int)),  g.2.2.2.1]
  post := fun g _ rv =>
    ⌜PCMRetCanon Nghttp2.Lib.Hd.hdTU_fn_hd_context_free.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 32) g.2.2.1 (.ptr (.typedef "nghttp2_mem" (.anonStruct [("mem_user_data", (.ptr .void)), ("malloc", (.typedef "nghttp2_malloc" (.fnPtr (.ptr .void) [(.typedef "size_t" (.int .u64)), (.ptr .void)] false))), ("free", (.typedef "nghttp2_free" (.fnPtr .void [(.ptr .void), (.ptr .void)] false))), ("calloc", (.typedef "nghttp2_calloc" (.fnPtr (.ptr .void) [(.typedef "size_t" (.int .u64)), (.typedef "size_t" (.int .u64)), (.ptr .void)] false))), ("realloc", (.typedef "nghttp2_realloc" (.fnPtr (.ptr .void) [(.ptr .void), (.typedef "size_t" (.int .u64)), (.ptr .void)] false)))]))) g.2.2.2.1

theorem hd_context_free_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "hd_context_free" ++ prog.globalEnv).lookup "hd_ringbuf_free" = none)
    (hce0 : enumConst? prog.tags "hd_ringbuf_free" = none)
    (hcp0 : prog.fnProtos "hd_ringbuf_free" = some ((PCMFnSpec.handed [(.ptr (.typedef "nghttp2_hd_ringbuf" (.anonStruct [("buffer", (.ptr (.ptr (.typedef "nghttp2_hd_entry" (.structTy "nghttp2_hd_entry"))))), ("mask", (.typedef "size_t" (.int .u64))), ("first", (.typedef "size_t" (.int .u64))), ("len", (.typedef "size_t" (.int .u64)))]))), (.ptr (.typedef "nghttp2_mem" (.anonStruct [("mem_user_data", (.ptr .void)), ("malloc", (.typedef "nghttp2_malloc" (.fnPtr (.ptr .void) [(.typedef "size_t" (.int .u64)), (.ptr .void)] false))), ("free", (.typedef "nghttp2_free" (.fnPtr .void [(.ptr .void), (.ptr .void)] false))), ("calloc", (.typedef "nghttp2_calloc" (.fnPtr (.ptr .void) [(.typedef "size_t" (.int .u64)), (.typedef "size_t" (.int .u64)), (.ptr .void)] false))), ("realloc", (.typedef "nghttp2_realloc" (.fnPtr (.ptr .void) [(.ptr .void), (.typedef "size_t" (.int .u64)), (.ptr .void)] false)))])))] false .void P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "nghttp2_hd_ringbuf" (.anonStruct [("buffer", (.ptr (.ptr (.typedef "nghttp2_hd_entry" (.structTy "nghttp2_hd_entry"))))), ("mask", (.typedef "size_t" (.int .u64))), ("first", (.typedef "size_t" (.int .u64))), ("len", (.typedef "size_t" (.int .u64)))]))), (.ptr (.typedef "nghttp2_mem" (.anonStruct [("mem_user_data", (.ptr .void)), ("malloc", (.typedef "nghttp2_malloc" (.fnPtr (.ptr .void) [(.typedef "size_t" (.int .u64)), (.ptr .void)] false))), ("free", (.typedef "nghttp2_free" (.fnPtr .void [(.ptr .void), (.ptr .void)] false))), ("calloc", (.typedef "nghttp2_calloc" (.fnPtr (.ptr .void) [(.typedef "size_t" (.int .u64)), (.typedef "size_t" (.int .u64)), (.ptr .void)] false))), ("realloc", (.typedef "nghttp2_realloc" (.fnPtr (.ptr .void) [(.ptr .void), (.typedef "size_t" (.int .u64)), (.ptr .void)] false)))])))] false .void P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "nghttp2_hd_ringbuf" (.anonStruct [("buffer", (.ptr (.ptr (.typedef "nghttp2_hd_entry" (.structTy "nghttp2_hd_entry"))))), ("mask", (.typedef "size_t" (.int .u64))), ("first", (.typedef "size_t" (.int .u64))), ("len", (.typedef "size_t" (.int .u64)))]))), (.ptr (.typedef "nghttp2_mem" (.anonStruct [("mem_user_data", (.ptr .void)), ("malloc", (.typedef "nghttp2_malloc" (.fnPtr (.ptr .void) [(.typedef "size_t" (.int .u64)), (.ptr .void)] false))), ("free", (.typedef "nghttp2_free" (.fnPtr .void [(.ptr .void), (.ptr .void)] false))), ("calloc", (.typedef "nghttp2_calloc" (.fnPtr (.ptr .void) [(.typedef "size_t" (.int .u64)), (.typedef "size_t" (.int .u64)), (.ptr .void)] false))), ("realloc", (.typedef "nghttp2_realloc" (.fnPtr (.ptr .void) [(.ptr .void), (.typedef "size_t" (.int .u64)), (.ptr .void)] false)))])))] false .void P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "hd_ringbuf_free" (PCMFnSpec.handed [(.ptr (.typedef "nghttp2_hd_ringbuf" (.anonStruct [("buffer", (.ptr (.ptr (.typedef "nghttp2_hd_entry" (.structTy "nghttp2_hd_entry"))))), ("mask", (.typedef "size_t" (.int .u64))), ("first", (.typedef "size_t" (.int .u64))), ("len", (.typedef "size_t" (.int .u64)))]))), (.ptr (.typedef "nghttp2_mem" (.anonStruct [("mem_user_data", (.ptr .void)), ("malloc", (.typedef "nghttp2_malloc" (.fnPtr (.ptr .void) [(.typedef "size_t" (.int .u64)), (.ptr .void)] false))), ("free", (.typedef "nghttp2_free" (.fnPtr .void [(.ptr .void), (.ptr .void)] false))), ("calloc", (.typedef "nghttp2_calloc" (.fnPtr (.ptr .void) [(.typedef "size_t" (.int .u64)), (.typedef "size_t" (.int .u64)), (.ptr .void)] false))), ("realloc", (.typedef "nghttp2_realloc" (.fnPtr (.ptr .void) [(.ptr .void), (.typedef "size_t" (.int .u64)), (.ptr .void)] false)))])))] false .void P0))
    (hfl0 : fieldLayout? prog.tags (.anonStruct [("hd_table", (.typedef "nghttp2_hd_ringbuf" (.anonStruct [("buffer", (.ptr (.ptr (.typedef "nghttp2_hd_entry" (.structTy "nghttp2_hd_entry"))))), ("mask", (.typedef "size_t" (.int .u64))), ("first", (.typedef "size_t" (.int .u64))), ("len", (.typedef "size_t" (.int .u64)))]))), ("mem", (.ptr (.typedef "nghttp2_mem" (.anonStruct [("mem_user_data", (.ptr .void)), ("malloc", (.typedef "nghttp2_malloc" (.fnPtr (.ptr .void) [(.typedef "size_t" (.int .u64)), (.ptr .void)] false))), ("free", (.typedef "nghttp2_free" (.fnPtr .void [(.ptr .void), (.ptr .void)] false))), ("calloc", (.typedef "nghttp2_calloc" (.fnPtr (.ptr .void) [(.typedef "size_t" (.int .u64)), (.typedef "size_t" (.int .u64)), (.ptr .void)] false))), ("realloc", (.typedef "nghttp2_realloc" (.fnPtr (.ptr .void) [(.ptr .void), (.typedef "size_t" (.int .u64)), (.ptr .void)] false)))])))), ("hd_table_bufsize", (.typedef "size_t" (.int .u64))), ("hd_table_bufsize_max", (.typedef "size_t" (.int .u64))), ("next_seq", (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))), ("bad", (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))]) "mem" = some (32, (.ptr (.typedef "nghttp2_mem" (.anonStruct [("mem_user_data", (.ptr .void)), ("malloc", (.typedef "nghttp2_malloc" (.fnPtr (.ptr .void) [(.typedef "size_t" (.int .u64)), (.ptr .void)] false))), ("free", (.typedef "nghttp2_free" (.fnPtr .void [(.ptr .void), (.ptr .void)] false))), ("calloc", (.typedef "nghttp2_calloc" (.fnPtr (.ptr .void) [(.typedef "size_t" (.int .u64)), (.typedef "size_t" (.int .u64)), (.ptr .void)] false))), ("realloc", (.typedef "nghttp2_realloc" (.fnPtr (.ptr .void) [(.ptr .void), (.typedef "size_t" (.int .u64)), (.ptr .void)] false)))]))))) :
    PCMBodyValid prog cfg ext n "hd_context_free" Nghttp2.Lib.Hd.hdTU_fn_hd_context_free (hd_context_free_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, q, v0, gc0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `hd_deflate_decide_indexing`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The body calls `entry_room`: the theorem assumes that it meets its inferred
specification (`hcv…`), and the cells that specification asks for are owned here.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def hd_deflate_decide_indexing_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Nghttp2.Lib.Hd.hdTU_fn_hd_deflate_decide_indexing.params.map (·.ty)
  retTy := Nghttp2.Lib.Hd.hdTU_fn_hd_deflate_decide_indexing.retTy
  ghost := BlockId × Nat × BlockId × Nat × BitVec 32 × Frac × BitVec 64 × BitVec 64 × BitVec 64
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .int .i32 g.2.2.2.2.1] ∧ g.2.1 + 48 < ptrDiffLimit ∧ g.2.2.2.1 + 24 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 48) g.2.2.2.2.2.1 (.typedef "size_t" (.int .u64)) (.int .u64 g.2.2.2.2.2.2.1) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 16) g.2.2.2.2.2.1 (.typedef "size_t" (.int .u64)) (.int .u64 g.2.2.2.2.2.2.2.1) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 24) g.2.2.2.2.2.1 (.typedef "size_t" (.int .u64)) (.int .u64 g.2.2.2.2.2.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon Nghttp2.Lib.Hd.hdTU_fn_hd_deflate_decide_indexing.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 48) g.2.2.2.2.2.1 (.typedef "size_t" (.int .u64)) (.int .u64 g.2.2.2.2.2.2.1) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 16) g.2.2.2.2.2.1 (.typedef "size_t" (.int .u64)) (.int .u64 g.2.2.2.2.2.2.2.1) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 24) g.2.2.2.2.2.1 (.typedef "size_t" (.int .u64)) (.int .u64 g.2.2.2.2.2.2.2.2)

theorem hd_deflate_decide_indexing_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hcl0 : (prog.fnStatics "hd_deflate_decide_indexing" ++ prog.globalEnv).lookup "entry_room" = none)
    (hce0 : enumConst? prog.tags "entry_room" = none)
    (hcp0 : prog.fnProtos "entry_room" = some ((Nghttp2.Proof.Inferred.LibHd.entry_room_inferred_spec prog.tags).retTy, (Nghttp2.Proof.Inferred.LibHd.entry_room_inferred_spec prog.tags).paramTys, (Nghttp2.Proof.Inferred.LibHd.entry_room_inferred_spec prog.tags).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "entry_room" (Nghttp2.Proof.Inferred.LibHd.entry_room_inferred_spec prog.tags))
    (hfl0 : fieldLayout? prog.tags (.anonStruct [("name", (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), ("value", (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), ("namelen", (.typedef "size_t" (.int .u64))), ("valuelen", (.typedef "size_t" (.int .u64))), ("flags", (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))]) "namelen" = some (16, (.typedef "size_t" (.int .u64))))
    (hfl1 : fieldLayout? prog.tags (.anonStruct [("name", (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), ("value", (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), ("namelen", (.typedef "size_t" (.int .u64))), ("valuelen", (.typedef "size_t" (.int .u64))), ("flags", (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))]) "valuelen" = some (24, (.typedef "size_t" (.int .u64))))
    (hfl2 : fieldLayout? prog.tags (.structTy "nghttp2_hd_deflater") "ctx" = some (0, (.typedef "nghttp2_hd_context" (.anonStruct [("hd_table", (.typedef "nghttp2_hd_ringbuf" (.anonStruct [("buffer", (.ptr (.ptr (.typedef "nghttp2_hd_entry" (.structTy "nghttp2_hd_entry"))))), ("mask", (.typedef "size_t" (.int .u64))), ("first", (.typedef "size_t" (.int .u64))), ("len", (.typedef "size_t" (.int .u64)))]))), ("mem", (.ptr (.typedef "nghttp2_mem" (.anonStruct [("mem_user_data", (.ptr .void)), ("malloc", (.typedef "nghttp2_malloc" (.fnPtr (.ptr .void) [(.typedef "size_t" (.int .u64)), (.ptr .void)] false))), ("free", (.typedef "nghttp2_free" (.fnPtr .void [(.ptr .void), (.ptr .void)] false))), ("calloc", (.typedef "nghttp2_calloc" (.fnPtr (.ptr .void) [(.typedef "size_t" (.int .u64)), (.typedef "size_t" (.int .u64)), (.ptr .void)] false))), ("realloc", (.typedef "nghttp2_realloc" (.fnPtr (.ptr .void) [(.ptr .void), (.typedef "size_t" (.int .u64)), (.ptr .void)] false)))])))), ("hd_table_bufsize", (.typedef "size_t" (.int .u64))), ("hd_table_bufsize_max", (.typedef "size_t" (.int .u64))), ("next_seq", (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))), ("bad", (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))]))))
    (hfl3 : fieldLayout? prog.tags (.anonStruct [("hd_table", (.typedef "nghttp2_hd_ringbuf" (.anonStruct [("buffer", (.ptr (.ptr (.typedef "nghttp2_hd_entry" (.structTy "nghttp2_hd_entry"))))), ("mask", (.typedef "size_t" (.int .u64))), ("first", (.typedef "size_t" (.int .u64))), ("len", (.typedef "size_t" (.int .u64)))]))), ("mem", (.ptr (.typedef "nghttp2_mem" (.anonStruct [("mem_user_data", (.ptr .void)), ("malloc", (.typedef "nghttp2_malloc" (.fnPtr (.ptr .void) [(.typedef "size_t" (.int .u64)), (.ptr .void)] false))), ("free", (.typedef "nghttp2_free" (.fnPtr .void [(.ptr .void), (.ptr .void)] false))), ("calloc", (.typedef "nghttp2_calloc" (.fnPtr (.ptr .void) [(.typedef "size_t" (.int .u64)), (.typedef "size_t" (.int .u64)), (.ptr .void)] false))), ("realloc", (.typedef "nghttp2_realloc" (.fnPtr (.ptr .void) [(.ptr .void), (.typedef "size_t" (.int .u64)), (.ptr .void)] false)))])))), ("hd_table_bufsize", (.typedef "size_t" (.int .u64))), ("hd_table_bufsize_max", (.typedef "size_t" (.int .u64))), ("next_seq", (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))), ("bad", (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))]) "hd_table_bufsize_max" = some (48, (.typedef "size_t" (.int .u64))))
    (hen0 : enumConst? prog.tags "NGHTTP2_TOKEN__PATH" = some 3)
    (hgl0 : (prog.fnStatics "hd_deflate_decide_indexing" ++ prog.globalEnv).lookup "NGHTTP2_TOKEN__PATH" = none)
    (hen1 : enumConst? prog.tags "NGHTTP2_HD_WITHOUT_INDEXING" = some 1)
    (hgl1 : (prog.fnStatics "hd_deflate_decide_indexing" ++ prog.globalEnv).lookup "NGHTTP2_HD_WITHOUT_INDEXING" = none)
    (hen2 : enumConst? prog.tags "NGHTTP2_TOKEN_AGE" = some 20)
    (hgl2 : (prog.fnStatics "hd_deflate_decide_indexing" ++ prog.globalEnv).lookup "NGHTTP2_TOKEN_AGE" = none)
    (hen3 : enumConst? prog.tags "NGHTTP2_TOKEN_CONTENT_LENGTH" = some 27)
    (hgl3 : (prog.fnStatics "hd_deflate_decide_indexing" ++ prog.globalEnv).lookup "NGHTTP2_TOKEN_CONTENT_LENGTH" = none)
    (hen4 : enumConst? prog.tags "NGHTTP2_TOKEN_ETAG" = some 33)
    (hgl4 : (prog.fnStatics "hd_deflate_decide_indexing" ++ prog.globalEnv).lookup "NGHTTP2_TOKEN_ETAG" = none)
    (hen5 : enumConst? prog.tags "NGHTTP2_TOKEN_IF_MODIFIED_SINCE" = some 39)
    (hgl5 : (prog.fnStatics "hd_deflate_decide_indexing" ++ prog.globalEnv).lookup "NGHTTP2_TOKEN_IF_MODIFIED_SINCE" = none)
    (hen6 : enumConst? prog.tags "NGHTTP2_TOKEN_IF_NONE_MATCH" = some 40)
    (hgl6 : (prog.fnStatics "hd_deflate_decide_indexing" ++ prog.globalEnv).lookup "NGHTTP2_TOKEN_IF_NONE_MATCH" = none)
    (hen7 : enumConst? prog.tags "NGHTTP2_TOKEN_LOCATION" = some 45)
    (hgl7 : (prog.fnStatics "hd_deflate_decide_indexing" ++ prog.globalEnv).lookup "NGHTTP2_TOKEN_LOCATION" = none)
    (hen8 : enumConst? prog.tags "NGHTTP2_TOKEN_SET_COOKIE" = some 54)
    (hgl8 : (prog.fnStatics "hd_deflate_decide_indexing" ++ prog.globalEnv).lookup "NGHTTP2_TOKEN_SET_COOKIE" = none)
    (hen9 : enumConst? prog.tags "NGHTTP2_HD_WITH_INDEXING" = some 0)
    (hgl9 : (prog.fnStatics "hd_deflate_decide_indexing" ++ prog.globalEnv).lookup "NGHTTP2_HD_WITH_INDEXING" = none) :
    PCMBodyValid prog cfg ext n "hd_deflate_decide_indexing" Nghttp2.Lib.Hd.hdTU_fn_hd_deflate_decide_indexing (hd_deflate_decide_indexing_inferred_spec prog.tags) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, _x2, q, v2, v0, v1⟩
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

/-- `hd_inflate_keep_free`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `nghttp2_rcbuf_decref`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def hd_inflate_keep_free_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Nghttp2.Lib.Hd.hdTU_fn_hd_inflate_keep_free.params.map (·.ty)
  retTy := Nghttp2.Lib.Hd.hdTU_fn_hd_inflate_keep_free.retTy
  ghost := BlockId × Nat × Val × Val × G0 × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 176 < ptrDiffLimit⌝ ∗
    PointsToRW tags g.1 (g.2.1 + 168) (.ptr (.typedef "nghttp2_rcbuf" (.structTy "nghttp2_rcbuf"))) g.2.2.1 ∗
    PointsToRW tags g.1 (g.2.1 + 176) (.ptr (.typedef "nghttp2_rcbuf" (.structTy "nghttp2_rcbuf"))) g.2.2.2.1 ∗
    P0 g.2.2.2.2.1 [g.2.2.2.1] ∗
    P0 g.2.2.2.2.2 [g.2.2.1]
  post := fun g _ rv =>
    ⌜PCMRetCanon Nghttp2.Lib.Hd.hdTU_fn_hd_inflate_keep_free.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 168) (.ptr (.typedef "nghttp2_rcbuf" (.structTy "nghttp2_rcbuf"))) ∗
    PointsToAny tags g.1 (g.2.1 + 176) (.ptr (.typedef "nghttp2_rcbuf" (.structTy "nghttp2_rcbuf")))

theorem hd_inflate_keep_free_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "hd_inflate_keep_free" ++ prog.globalEnv).lookup "nghttp2_rcbuf_decref" = none)
    (hce0 : enumConst? prog.tags "nghttp2_rcbuf_decref" = none)
    (hcp0 : prog.fnProtos "nghttp2_rcbuf_decref" = some ((PCMFnSpec.handed [(.ptr (.typedef "nghttp2_rcbuf" (.structTy "nghttp2_rcbuf")))] false .void P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "nghttp2_rcbuf" (.structTy "nghttp2_rcbuf")))] false .void P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "nghttp2_rcbuf" (.structTy "nghttp2_rcbuf")))] false .void P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "nghttp2_rcbuf_decref" (PCMFnSpec.handed [(.ptr (.typedef "nghttp2_rcbuf" (.structTy "nghttp2_rcbuf")))] false .void P0))
    (hfl0 : fieldLayout? prog.tags (.structTy "nghttp2_hd_inflater") "nv_value_keep" = some (176, (.ptr (.typedef "nghttp2_rcbuf" (.structTy "nghttp2_rcbuf")))))
    (hfl1 : fieldLayout? prog.tags (.structTy "nghttp2_hd_inflater") "nv_name_keep" = some (168, (.ptr (.typedef "nghttp2_rcbuf" (.structTy "nghttp2_rcbuf"))))) :
    PCMBodyValid prog cfg ext n "hd_inflate_keep_free" Nghttp2.Lib.Hd.hdTU_fn_hd_inflate_keep_free (hd_inflate_keep_free_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, v1, v0, gc0, gc1⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `memeq`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `memcmp`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def memeq_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Nghttp2.Lib.Hd.hdTU_fn_memeq.params.map (·.ty)
  retTy := Nghttp2.Lib.Hd.hdTU_fn_memeq.retTy
  ghost := BlockId × Nat × BlockId × Nat × BitVec 64 × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .int .u64 g.2.2.2.2.1] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)), Val.int IntKind.u64 g.2.2.2.2.1]
  post := fun _ _ rv => ⌜PCMRetCanon Nghttp2.Lib.Hd.hdTU_fn_memeq.retTy rv⌝

theorem memeq_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "memeq" ++ prog.globalEnv).lookup "memcmp" = none)
    (hce0 : enumConst? prog.tags "memcmp" = none)
    (hcp0 : prog.fnProtos "memcmp" = some ((PCMFnSpec.handed [(.ptr (.const_ .void)), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64))] false (.int .i32) P0).retTy, (PCMFnSpec.handed [(.ptr (.const_ .void)), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64))] false (.int .i32) P0).paramTys, (PCMFnSpec.handed [(.ptr (.const_ .void)), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64))] false (.int .i32) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "memcmp" (PCMFnSpec.handed [(.ptr (.const_ .void)), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64))] false (.int .i32) P0)) :
    PCMBodyValid prog cfg ext n "memeq" Nghttp2.Lib.Hd.hdTU_fn_memeq (memeq_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, _x2, gc0⟩
  have ⟨⟨heq, _hlim0, _hlim1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 _
  subst _ha0
  subst _ha1
  injection _ha2 with _ _hb2
  replace _hb2 := _hb2.symm
  subst _hb2
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `name_eq`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `memeq`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def name_eq_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Nghttp2.Lib.Hd.hdTU_fn_name_eq.params.map (·.ty)
  retTy := Nghttp2.Lib.Hd.hdTU_fn_name_eq.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat × Frac × Val × BitVec 64 × Val × BitVec 64 × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 + 16 < ptrDiffLimit ∧ g.2.2.2.2.2.1 + 24 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.2.2.2.2.1 (.ptr (.typedef "nghttp2_rcbuf" (.structTy "nghttp2_rcbuf"))) (.ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int))) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 0) g.2.2.2.2.2.2.1 (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))) g.2.2.2.2.2.2.2.1 ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 16) g.2.2.2.2.2.2.1 (.typedef "size_t" (.int .u64)) (.int .u64 g.2.2.2.2.2.2.2.2.1) ∗
    PointsTo tags g.2.2.2.2.1 (g.2.2.2.2.2.1 + 16) g.2.2.2.2.2.2.1 (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))) g.2.2.2.2.2.2.2.2.2.1 ∗
    PointsTo tags g.2.2.2.2.1 (g.2.2.2.2.2.1 + 24) g.2.2.2.2.2.2.1 (.typedef "size_t" (.int .u64)) (.int .u64 g.2.2.2.2.2.2.2.2.2.2.1) ∗
    P0 g.2.2.2.2.2.2.2.2.2.2.2 [g.2.2.2.2.2.2.2.2.2.1, g.2.2.2.2.2.2.2.1, Val.int IntKind.u64 g.2.2.2.2.2.2.2.2.1]
  post := fun _ _ rv => ⌜PCMRetCanon Nghttp2.Lib.Hd.hdTU_fn_name_eq.retTy rv⌝

theorem name_eq_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "name_eq" ++ prog.globalEnv).lookup "memeq" = none)
    (hce0 : enumConst? prog.tags "memeq" = none)
    (hcp0 : prog.fnProtos "memeq" = some ((PCMFnSpec.handed [(.ptr (.const_ .void)), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64))] false (.int .i32) P0).retTy, (PCMFnSpec.handed [(.ptr (.const_ .void)), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64))] false (.int .i32) P0).paramTys, (PCMFnSpec.handed [(.ptr (.const_ .void)), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64))] false (.int .i32) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "memeq" (PCMFnSpec.handed [(.ptr (.const_ .void)), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64))] false (.int .i32) P0))
    (hfl0 : fieldLayout? prog.tags (.anonStruct [("name", (.ptr (.typedef "nghttp2_rcbuf" (.structTy "nghttp2_rcbuf")))), ("value", (.ptr (.typedef "nghttp2_rcbuf" (.structTy "nghttp2_rcbuf")))), ("token", (.typedef "int32_t" (.typedef "__int32_t" (.int .i32)))), ("flags", (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))]) "name" = some (0, (.ptr (.typedef "nghttp2_rcbuf" (.structTy "nghttp2_rcbuf")))))
    (hfl1 : fieldLayout? prog.tags (.structTy "nghttp2_rcbuf") "len" = some (24, (.typedef "size_t" (.int .u64))))
    (hfl2 : fieldLayout? prog.tags (.anonStruct [("name", (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), ("value", (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), ("namelen", (.typedef "size_t" (.int .u64))), ("valuelen", (.typedef "size_t" (.int .u64))), ("flags", (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))]) "namelen" = some (16, (.typedef "size_t" (.int .u64))))
    (hfl3 : fieldLayout? prog.tags (.structTy "nghttp2_rcbuf") "base" = some (16, (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))
    (hfl4 : fieldLayout? prog.tags (.anonStruct [("name", (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), ("value", (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), ("namelen", (.typedef "size_t" (.int .u64))), ("valuelen", (.typedef "size_t" (.int .u64))), ("flags", (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))]) "name" = some (0, (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))) :
    PCMBodyValid prog cfg ext n "name_eq" Nghttp2.Lib.Hd.hdTU_fn_name_eq (name_eq_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, b2, o2, q, v4, v2, v3, v1, gc0⟩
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

/-- `nghttp2_hd_decode_length`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `decode_length`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def nghttp2_hd_decode_length_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Nghttp2.Lib.Hd.hdTU_fn_nghttp2_hd_decode_length.params.map (·.ty)
  retTy := Nghttp2.Lib.Hd.hdTU_fn_nghttp2_hd_decode_length.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat × BitVec 32 × BitVec 64 × BlockId × Nat × BlockId × Nat × BitVec 64 × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int)), .int .u32 g.2.2.2.2.2.2.1, .int .u64 g.2.2.2.2.2.2.2.1, .ptr g.2.2.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.2.2.1 : Int)), .ptr g.2.2.2.2.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.2.2.2.2.1 : Int)), .int .u64 g.2.2.2.2.2.2.2.2.2.2.2.2.1] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.2.2.2.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)), Val.ptr g.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.1 : Int)),  Val.int IntKind.u32 g.2.2.2.2.2.2.1, Val.int IntKind.u64 g.2.2.2.2.2.2.2.1, Val.ptr g.2.2.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.2.2.1 : Int)),  Val.ptr g.2.2.2.2.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.2.2.2.2.1 : Int)), Val.int IntKind.u64 g.2.2.2.2.2.2.2.2.2.2.2.2.1]
  post := fun _ _ rv => ⌜PCMRetCanon Nghttp2.Lib.Hd.hdTU_fn_nghttp2_hd_decode_length.retTy rv⌝

theorem nghttp2_hd_decode_length_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "nghttp2_hd_decode_length" ++ prog.globalEnv).lookup "decode_length" = none)
    (hce0 : enumConst? prog.tags "decode_length" = none)
    (hcp0 : prog.fnProtos "decode_length" = some ((PCMFnSpec.handed [(.ptr (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))), (.ptr (.typedef "size_t" (.int .u64))), (.ptr (.int .i32)), (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))), (.typedef "size_t" (.int .u64)), (.ptr (.const_ (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), (.ptr (.const_ (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), (.typedef "size_t" (.int .u64))] false (.typedef "nghttp2_ssize" (.typedef "ptrdiff_t" (.int .i64))) P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))), (.ptr (.typedef "size_t" (.int .u64))), (.ptr (.int .i32)), (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))), (.typedef "size_t" (.int .u64)), (.ptr (.const_ (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), (.ptr (.const_ (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), (.typedef "size_t" (.int .u64))] false (.typedef "nghttp2_ssize" (.typedef "ptrdiff_t" (.int .i64))) P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))), (.ptr (.typedef "size_t" (.int .u64))), (.ptr (.int .i32)), (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))), (.typedef "size_t" (.int .u64)), (.ptr (.const_ (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), (.ptr (.const_ (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), (.typedef "size_t" (.int .u64))] false (.typedef "nghttp2_ssize" (.typedef "ptrdiff_t" (.int .i64))) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "decode_length" (PCMFnSpec.handed [(.ptr (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))), (.ptr (.typedef "size_t" (.int .u64))), (.ptr (.int .i32)), (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))), (.typedef "size_t" (.int .u64)), (.ptr (.const_ (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), (.ptr (.const_ (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), (.typedef "size_t" (.int .u64))] false (.typedef "nghttp2_ssize" (.typedef "ptrdiff_t" (.int .i64))) P0)) :
    PCMBodyValid prog cfg ext n "nghttp2_hd_decode_length" Nghttp2.Lib.Hd.hdTU_fn_nghttp2_hd_decode_length (nghttp2_hd_decode_length_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, b2, o2, _x3, _x4, b5, o5, b6, o6, _x7, gc0⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2, _hlim3, _hlim4⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2 _hlim3 _hlim4
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 heq
  injection heq with _ha3 heq
  injection heq with _ha4 heq
  injection heq with _ha5 heq
  injection heq with _ha6 heq
  injection heq with _ha7 _
  subst _ha0
  subst _ha1
  subst _ha2
  subst _ha5
  subst _ha6
  injection _ha3 with _ _hb3
  replace _hb3 := _hb3.symm
  subst _hb3
  injection _ha4 with _ _hb4
  replace _hb4 := _hb4.symm
  subst _hb4
  injection _ha7 with _ _hb7
  replace _hb7 := _hb7.symm
  subst _hb7
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `nghttp2_hd_deflate_free`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `hd_context_free`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def nghttp2_hd_deflate_free_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Nghttp2.Lib.Hd.hdTU_fn_nghttp2_hd_deflate_free.params.map (·.ty)
  retTy := Nghttp2.Lib.Hd.hdTU_fn_nghttp2_hd_deflate_free.retTy
  ghost := BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2 [Val.ptr g.1 (Int64.ofInt (↑(g.2.1 + 0) : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Nghttp2.Lib.Hd.hdTU_fn_nghttp2_hd_deflate_free.retTy rv⌝

theorem nghttp2_hd_deflate_free_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "nghttp2_hd_deflate_free" ++ prog.globalEnv).lookup "hd_context_free" = none)
    (hce0 : enumConst? prog.tags "hd_context_free" = none)
    (hcp0 : prog.fnProtos "hd_context_free" = some ((PCMFnSpec.handed [(.ptr (.typedef "nghttp2_hd_context" (.anonStruct [("hd_table", (.typedef "nghttp2_hd_ringbuf" (.anonStruct [("buffer", (.ptr (.ptr (.typedef "nghttp2_hd_entry" (.structTy "nghttp2_hd_entry"))))), ("mask", (.typedef "size_t" (.int .u64))), ("first", (.typedef "size_t" (.int .u64))), ("len", (.typedef "size_t" (.int .u64)))]))), ("mem", (.ptr (.typedef "nghttp2_mem" (.anonStruct [("mem_user_data", (.ptr .void)), ("malloc", (.typedef "nghttp2_malloc" (.fnPtr (.ptr .void) [(.typedef "size_t" (.int .u64)), (.ptr .void)] false))), ("free", (.typedef "nghttp2_free" (.fnPtr .void [(.ptr .void), (.ptr .void)] false))), ("calloc", (.typedef "nghttp2_calloc" (.fnPtr (.ptr .void) [(.typedef "size_t" (.int .u64)), (.typedef "size_t" (.int .u64)), (.ptr .void)] false))), ("realloc", (.typedef "nghttp2_realloc" (.fnPtr (.ptr .void) [(.ptr .void), (.typedef "size_t" (.int .u64)), (.ptr .void)] false)))])))), ("hd_table_bufsize", (.typedef "size_t" (.int .u64))), ("hd_table_bufsize_max", (.typedef "size_t" (.int .u64))), ("next_seq", (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))), ("bad", (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))])))] false .void P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "nghttp2_hd_context" (.anonStruct [("hd_table", (.typedef "nghttp2_hd_ringbuf" (.anonStruct [("buffer", (.ptr (.ptr (.typedef "nghttp2_hd_entry" (.structTy "nghttp2_hd_entry"))))), ("mask", (.typedef "size_t" (.int .u64))), ("first", (.typedef "size_t" (.int .u64))), ("len", (.typedef "size_t" (.int .u64)))]))), ("mem", (.ptr (.typedef "nghttp2_mem" (.anonStruct [("mem_user_data", (.ptr .void)), ("malloc", (.typedef "nghttp2_malloc" (.fnPtr (.ptr .void) [(.typedef "size_t" (.int .u64)), (.ptr .void)] false))), ("free", (.typedef "nghttp2_free" (.fnPtr .void [(.ptr .void), (.ptr .void)] false))), ("calloc", (.typedef "nghttp2_calloc" (.fnPtr (.ptr .void) [(.typedef "size_t" (.int .u64)), (.typedef "size_t" (.int .u64)), (.ptr .void)] false))), ("realloc", (.typedef "nghttp2_realloc" (.fnPtr (.ptr .void) [(.ptr .void), (.typedef "size_t" (.int .u64)), (.ptr .void)] false)))])))), ("hd_table_bufsize", (.typedef "size_t" (.int .u64))), ("hd_table_bufsize_max", (.typedef "size_t" (.int .u64))), ("next_seq", (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))), ("bad", (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))])))] false .void P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "nghttp2_hd_context" (.anonStruct [("hd_table", (.typedef "nghttp2_hd_ringbuf" (.anonStruct [("buffer", (.ptr (.ptr (.typedef "nghttp2_hd_entry" (.structTy "nghttp2_hd_entry"))))), ("mask", (.typedef "size_t" (.int .u64))), ("first", (.typedef "size_t" (.int .u64))), ("len", (.typedef "size_t" (.int .u64)))]))), ("mem", (.ptr (.typedef "nghttp2_mem" (.anonStruct [("mem_user_data", (.ptr .void)), ("malloc", (.typedef "nghttp2_malloc" (.fnPtr (.ptr .void) [(.typedef "size_t" (.int .u64)), (.ptr .void)] false))), ("free", (.typedef "nghttp2_free" (.fnPtr .void [(.ptr .void), (.ptr .void)] false))), ("calloc", (.typedef "nghttp2_calloc" (.fnPtr (.ptr .void) [(.typedef "size_t" (.int .u64)), (.typedef "size_t" (.int .u64)), (.ptr .void)] false))), ("realloc", (.typedef "nghttp2_realloc" (.fnPtr (.ptr .void) [(.ptr .void), (.typedef "size_t" (.int .u64)), (.ptr .void)] false)))])))), ("hd_table_bufsize", (.typedef "size_t" (.int .u64))), ("hd_table_bufsize_max", (.typedef "size_t" (.int .u64))), ("next_seq", (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))), ("bad", (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))])))] false .void P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "hd_context_free" (PCMFnSpec.handed [(.ptr (.typedef "nghttp2_hd_context" (.anonStruct [("hd_table", (.typedef "nghttp2_hd_ringbuf" (.anonStruct [("buffer", (.ptr (.ptr (.typedef "nghttp2_hd_entry" (.structTy "nghttp2_hd_entry"))))), ("mask", (.typedef "size_t" (.int .u64))), ("first", (.typedef "size_t" (.int .u64))), ("len", (.typedef "size_t" (.int .u64)))]))), ("mem", (.ptr (.typedef "nghttp2_mem" (.anonStruct [("mem_user_data", (.ptr .void)), ("malloc", (.typedef "nghttp2_malloc" (.fnPtr (.ptr .void) [(.typedef "size_t" (.int .u64)), (.ptr .void)] false))), ("free", (.typedef "nghttp2_free" (.fnPtr .void [(.ptr .void), (.ptr .void)] false))), ("calloc", (.typedef "nghttp2_calloc" (.fnPtr (.ptr .void) [(.typedef "size_t" (.int .u64)), (.typedef "size_t" (.int .u64)), (.ptr .void)] false))), ("realloc", (.typedef "nghttp2_realloc" (.fnPtr (.ptr .void) [(.ptr .void), (.typedef "size_t" (.int .u64)), (.ptr .void)] false)))])))), ("hd_table_bufsize", (.typedef "size_t" (.int .u64))), ("hd_table_bufsize_max", (.typedef "size_t" (.int .u64))), ("next_seq", (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))), ("bad", (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))])))] false .void P0))
    (hfl0 : fieldLayout? prog.tags (.structTy "nghttp2_hd_deflater") "ctx" = some (0, (.typedef "nghttp2_hd_context" (.anonStruct [("hd_table", (.typedef "nghttp2_hd_ringbuf" (.anonStruct [("buffer", (.ptr (.ptr (.typedef "nghttp2_hd_entry" (.structTy "nghttp2_hd_entry"))))), ("mask", (.typedef "size_t" (.int .u64))), ("first", (.typedef "size_t" (.int .u64))), ("len", (.typedef "size_t" (.int .u64)))]))), ("mem", (.ptr (.typedef "nghttp2_mem" (.anonStruct [("mem_user_data", (.ptr .void)), ("malloc", (.typedef "nghttp2_malloc" (.fnPtr (.ptr .void) [(.typedef "size_t" (.int .u64)), (.ptr .void)] false))), ("free", (.typedef "nghttp2_free" (.fnPtr .void [(.ptr .void), (.ptr .void)] false))), ("calloc", (.typedef "nghttp2_calloc" (.fnPtr (.ptr .void) [(.typedef "size_t" (.int .u64)), (.typedef "size_t" (.int .u64)), (.ptr .void)] false))), ("realloc", (.typedef "nghttp2_realloc" (.fnPtr (.ptr .void) [(.ptr .void), (.typedef "size_t" (.int .u64)), (.ptr .void)] false)))])))), ("hd_table_bufsize", (.typedef "size_t" (.int .u64))), ("hd_table_bufsize_max", (.typedef "size_t" (.int .u64))), ("next_seq", (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))), ("bad", (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))])))) :
    PCMBodyValid prog cfg ext n "nghttp2_hd_deflate_free" Nghttp2.Lib.Hd.hdTU_fn_nghttp2_hd_deflate_free (nghttp2_hd_deflate_free_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, gc0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `nghttp2_hd_deflate_get_num_table_entries`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `get_max_index`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def nghttp2_hd_deflate_get_num_table_entries_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Nghttp2.Lib.Hd.hdTU_fn_nghttp2_hd_deflate_get_num_table_entries.params.map (·.ty)
  retTy := Nghttp2.Lib.Hd.hdTU_fn_nghttp2_hd_deflate_get_num_table_entries.retTy
  ghost := BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2 [Val.ptr g.1 (Int64.ofInt (↑(g.2.1 + 0) : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Nghttp2.Lib.Hd.hdTU_fn_nghttp2_hd_deflate_get_num_table_entries.retTy rv⌝

theorem nghttp2_hd_deflate_get_num_table_entries_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "nghttp2_hd_deflate_get_num_table_entries" ++ prog.globalEnv).lookup "get_max_index" = none)
    (hce0 : enumConst? prog.tags "get_max_index" = none)
    (hcp0 : prog.fnProtos "get_max_index" = some ((PCMFnSpec.handed [(.ptr (.typedef "nghttp2_hd_context" (.anonStruct [("hd_table", (.typedef "nghttp2_hd_ringbuf" (.anonStruct [("buffer", (.ptr (.ptr (.typedef "nghttp2_hd_entry" (.structTy "nghttp2_hd_entry"))))), ("mask", (.typedef "size_t" (.int .u64))), ("first", (.typedef "size_t" (.int .u64))), ("len", (.typedef "size_t" (.int .u64)))]))), ("mem", (.ptr (.typedef "nghttp2_mem" (.anonStruct [("mem_user_data", (.ptr .void)), ("malloc", (.typedef "nghttp2_malloc" (.fnPtr (.ptr .void) [(.typedef "size_t" (.int .u64)), (.ptr .void)] false))), ("free", (.typedef "nghttp2_free" (.fnPtr .void [(.ptr .void), (.ptr .void)] false))), ("calloc", (.typedef "nghttp2_calloc" (.fnPtr (.ptr .void) [(.typedef "size_t" (.int .u64)), (.typedef "size_t" (.int .u64)), (.ptr .void)] false))), ("realloc", (.typedef "nghttp2_realloc" (.fnPtr (.ptr .void) [(.ptr .void), (.typedef "size_t" (.int .u64)), (.ptr .void)] false)))])))), ("hd_table_bufsize", (.typedef "size_t" (.int .u64))), ("hd_table_bufsize_max", (.typedef "size_t" (.int .u64))), ("next_seq", (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))), ("bad", (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))])))] false (.typedef "size_t" (.int .u64)) P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "nghttp2_hd_context" (.anonStruct [("hd_table", (.typedef "nghttp2_hd_ringbuf" (.anonStruct [("buffer", (.ptr (.ptr (.typedef "nghttp2_hd_entry" (.structTy "nghttp2_hd_entry"))))), ("mask", (.typedef "size_t" (.int .u64))), ("first", (.typedef "size_t" (.int .u64))), ("len", (.typedef "size_t" (.int .u64)))]))), ("mem", (.ptr (.typedef "nghttp2_mem" (.anonStruct [("mem_user_data", (.ptr .void)), ("malloc", (.typedef "nghttp2_malloc" (.fnPtr (.ptr .void) [(.typedef "size_t" (.int .u64)), (.ptr .void)] false))), ("free", (.typedef "nghttp2_free" (.fnPtr .void [(.ptr .void), (.ptr .void)] false))), ("calloc", (.typedef "nghttp2_calloc" (.fnPtr (.ptr .void) [(.typedef "size_t" (.int .u64)), (.typedef "size_t" (.int .u64)), (.ptr .void)] false))), ("realloc", (.typedef "nghttp2_realloc" (.fnPtr (.ptr .void) [(.ptr .void), (.typedef "size_t" (.int .u64)), (.ptr .void)] false)))])))), ("hd_table_bufsize", (.typedef "size_t" (.int .u64))), ("hd_table_bufsize_max", (.typedef "size_t" (.int .u64))), ("next_seq", (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))), ("bad", (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))])))] false (.typedef "size_t" (.int .u64)) P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "nghttp2_hd_context" (.anonStruct [("hd_table", (.typedef "nghttp2_hd_ringbuf" (.anonStruct [("buffer", (.ptr (.ptr (.typedef "nghttp2_hd_entry" (.structTy "nghttp2_hd_entry"))))), ("mask", (.typedef "size_t" (.int .u64))), ("first", (.typedef "size_t" (.int .u64))), ("len", (.typedef "size_t" (.int .u64)))]))), ("mem", (.ptr (.typedef "nghttp2_mem" (.anonStruct [("mem_user_data", (.ptr .void)), ("malloc", (.typedef "nghttp2_malloc" (.fnPtr (.ptr .void) [(.typedef "size_t" (.int .u64)), (.ptr .void)] false))), ("free", (.typedef "nghttp2_free" (.fnPtr .void [(.ptr .void), (.ptr .void)] false))), ("calloc", (.typedef "nghttp2_calloc" (.fnPtr (.ptr .void) [(.typedef "size_t" (.int .u64)), (.typedef "size_t" (.int .u64)), (.ptr .void)] false))), ("realloc", (.typedef "nghttp2_realloc" (.fnPtr (.ptr .void) [(.ptr .void), (.typedef "size_t" (.int .u64)), (.ptr .void)] false)))])))), ("hd_table_bufsize", (.typedef "size_t" (.int .u64))), ("hd_table_bufsize_max", (.typedef "size_t" (.int .u64))), ("next_seq", (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))), ("bad", (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))])))] false (.typedef "size_t" (.int .u64)) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "get_max_index" (PCMFnSpec.handed [(.ptr (.typedef "nghttp2_hd_context" (.anonStruct [("hd_table", (.typedef "nghttp2_hd_ringbuf" (.anonStruct [("buffer", (.ptr (.ptr (.typedef "nghttp2_hd_entry" (.structTy "nghttp2_hd_entry"))))), ("mask", (.typedef "size_t" (.int .u64))), ("first", (.typedef "size_t" (.int .u64))), ("len", (.typedef "size_t" (.int .u64)))]))), ("mem", (.ptr (.typedef "nghttp2_mem" (.anonStruct [("mem_user_data", (.ptr .void)), ("malloc", (.typedef "nghttp2_malloc" (.fnPtr (.ptr .void) [(.typedef "size_t" (.int .u64)), (.ptr .void)] false))), ("free", (.typedef "nghttp2_free" (.fnPtr .void [(.ptr .void), (.ptr .void)] false))), ("calloc", (.typedef "nghttp2_calloc" (.fnPtr (.ptr .void) [(.typedef "size_t" (.int .u64)), (.typedef "size_t" (.int .u64)), (.ptr .void)] false))), ("realloc", (.typedef "nghttp2_realloc" (.fnPtr (.ptr .void) [(.ptr .void), (.typedef "size_t" (.int .u64)), (.ptr .void)] false)))])))), ("hd_table_bufsize", (.typedef "size_t" (.int .u64))), ("hd_table_bufsize_max", (.typedef "size_t" (.int .u64))), ("next_seq", (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))), ("bad", (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))])))] false (.typedef "size_t" (.int .u64)) P0))
    (hfl0 : fieldLayout? prog.tags (.structTy "nghttp2_hd_deflater") "ctx" = some (0, (.typedef "nghttp2_hd_context" (.anonStruct [("hd_table", (.typedef "nghttp2_hd_ringbuf" (.anonStruct [("buffer", (.ptr (.ptr (.typedef "nghttp2_hd_entry" (.structTy "nghttp2_hd_entry"))))), ("mask", (.typedef "size_t" (.int .u64))), ("first", (.typedef "size_t" (.int .u64))), ("len", (.typedef "size_t" (.int .u64)))]))), ("mem", (.ptr (.typedef "nghttp2_mem" (.anonStruct [("mem_user_data", (.ptr .void)), ("malloc", (.typedef "nghttp2_malloc" (.fnPtr (.ptr .void) [(.typedef "size_t" (.int .u64)), (.ptr .void)] false))), ("free", (.typedef "nghttp2_free" (.fnPtr .void [(.ptr .void), (.ptr .void)] false))), ("calloc", (.typedef "nghttp2_calloc" (.fnPtr (.ptr .void) [(.typedef "size_t" (.int .u64)), (.typedef "size_t" (.int .u64)), (.ptr .void)] false))), ("realloc", (.typedef "nghttp2_realloc" (.fnPtr (.ptr .void) [(.ptr .void), (.typedef "size_t" (.int .u64)), (.ptr .void)] false)))])))), ("hd_table_bufsize", (.typedef "size_t" (.int .u64))), ("hd_table_bufsize_max", (.typedef "size_t" (.int .u64))), ("next_seq", (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))), ("bad", (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))])))) :
    PCMBodyValid prog cfg ext n "nghttp2_hd_deflate_get_num_table_entries" Nghttp2.Lib.Hd.hdTU_fn_nghttp2_hd_deflate_get_num_table_entries (nghttp2_hd_deflate_get_num_table_entries_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, gc0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `nghttp2_hd_deflate_get_table_entry`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `hd_get_table_entry`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def nghttp2_hd_deflate_get_table_entry_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Nghttp2.Lib.Hd.hdTU_fn_nghttp2_hd_deflate_get_table_entry.params.map (·.ty)
  retTy := Nghttp2.Lib.Hd.hdTU_fn_nghttp2_hd_deflate_get_table_entry.retTy
  ghost := BlockId × Nat × BitVec 64 × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .u64 g.2.2.1] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑(g.2.1 + 0) : Int)), Val.int IntKind.u64 g.2.2.1]
  post := fun _ _ rv => ⌜PCMRetCanon Nghttp2.Lib.Hd.hdTU_fn_nghttp2_hd_deflate_get_table_entry.retTy rv⌝

theorem nghttp2_hd_deflate_get_table_entry_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "nghttp2_hd_deflate_get_table_entry" ++ prog.globalEnv).lookup "hd_get_table_entry" = none)
    (hce0 : enumConst? prog.tags "hd_get_table_entry" = none)
    (hcp0 : prog.fnProtos "hd_get_table_entry" = some ((PCMFnSpec.handed [(.ptr (.typedef "nghttp2_hd_context" (.anonStruct [("hd_table", (.typedef "nghttp2_hd_ringbuf" (.anonStruct [("buffer", (.ptr (.ptr (.typedef "nghttp2_hd_entry" (.structTy "nghttp2_hd_entry"))))), ("mask", (.typedef "size_t" (.int .u64))), ("first", (.typedef "size_t" (.int .u64))), ("len", (.typedef "size_t" (.int .u64)))]))), ("mem", (.ptr (.typedef "nghttp2_mem" (.anonStruct [("mem_user_data", (.ptr .void)), ("malloc", (.typedef "nghttp2_malloc" (.fnPtr (.ptr .void) [(.typedef "size_t" (.int .u64)), (.ptr .void)] false))), ("free", (.typedef "nghttp2_free" (.fnPtr .void [(.ptr .void), (.ptr .void)] false))), ("calloc", (.typedef "nghttp2_calloc" (.fnPtr (.ptr .void) [(.typedef "size_t" (.int .u64)), (.typedef "size_t" (.int .u64)), (.ptr .void)] false))), ("realloc", (.typedef "nghttp2_realloc" (.fnPtr (.ptr .void) [(.ptr .void), (.typedef "size_t" (.int .u64)), (.ptr .void)] false)))])))), ("hd_table_bufsize", (.typedef "size_t" (.int .u64))), ("hd_table_bufsize_max", (.typedef "size_t" (.int .u64))), ("next_seq", (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))), ("bad", (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))]))), (.typedef "size_t" (.int .u64))] false (.ptr (.const_ (.typedef "nghttp2_nv" (.anonStruct [("name", (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), ("value", (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), ("namelen", (.typedef "size_t" (.int .u64))), ("valuelen", (.typedef "size_t" (.int .u64))), ("flags", (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))])))) P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "nghttp2_hd_context" (.anonStruct [("hd_table", (.typedef "nghttp2_hd_ringbuf" (.anonStruct [("buffer", (.ptr (.ptr (.typedef "nghttp2_hd_entry" (.structTy "nghttp2_hd_entry"))))), ("mask", (.typedef "size_t" (.int .u64))), ("first", (.typedef "size_t" (.int .u64))), ("len", (.typedef "size_t" (.int .u64)))]))), ("mem", (.ptr (.typedef "nghttp2_mem" (.anonStruct [("mem_user_data", (.ptr .void)), ("malloc", (.typedef "nghttp2_malloc" (.fnPtr (.ptr .void) [(.typedef "size_t" (.int .u64)), (.ptr .void)] false))), ("free", (.typedef "nghttp2_free" (.fnPtr .void [(.ptr .void), (.ptr .void)] false))), ("calloc", (.typedef "nghttp2_calloc" (.fnPtr (.ptr .void) [(.typedef "size_t" (.int .u64)), (.typedef "size_t" (.int .u64)), (.ptr .void)] false))), ("realloc", (.typedef "nghttp2_realloc" (.fnPtr (.ptr .void) [(.ptr .void), (.typedef "size_t" (.int .u64)), (.ptr .void)] false)))])))), ("hd_table_bufsize", (.typedef "size_t" (.int .u64))), ("hd_table_bufsize_max", (.typedef "size_t" (.int .u64))), ("next_seq", (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))), ("bad", (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))]))), (.typedef "size_t" (.int .u64))] false (.ptr (.const_ (.typedef "nghttp2_nv" (.anonStruct [("name", (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), ("value", (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), ("namelen", (.typedef "size_t" (.int .u64))), ("valuelen", (.typedef "size_t" (.int .u64))), ("flags", (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))])))) P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "nghttp2_hd_context" (.anonStruct [("hd_table", (.typedef "nghttp2_hd_ringbuf" (.anonStruct [("buffer", (.ptr (.ptr (.typedef "nghttp2_hd_entry" (.structTy "nghttp2_hd_entry"))))), ("mask", (.typedef "size_t" (.int .u64))), ("first", (.typedef "size_t" (.int .u64))), ("len", (.typedef "size_t" (.int .u64)))]))), ("mem", (.ptr (.typedef "nghttp2_mem" (.anonStruct [("mem_user_data", (.ptr .void)), ("malloc", (.typedef "nghttp2_malloc" (.fnPtr (.ptr .void) [(.typedef "size_t" (.int .u64)), (.ptr .void)] false))), ("free", (.typedef "nghttp2_free" (.fnPtr .void [(.ptr .void), (.ptr .void)] false))), ("calloc", (.typedef "nghttp2_calloc" (.fnPtr (.ptr .void) [(.typedef "size_t" (.int .u64)), (.typedef "size_t" (.int .u64)), (.ptr .void)] false))), ("realloc", (.typedef "nghttp2_realloc" (.fnPtr (.ptr .void) [(.ptr .void), (.typedef "size_t" (.int .u64)), (.ptr .void)] false)))])))), ("hd_table_bufsize", (.typedef "size_t" (.int .u64))), ("hd_table_bufsize_max", (.typedef "size_t" (.int .u64))), ("next_seq", (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))), ("bad", (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))]))), (.typedef "size_t" (.int .u64))] false (.ptr (.const_ (.typedef "nghttp2_nv" (.anonStruct [("name", (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), ("value", (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), ("namelen", (.typedef "size_t" (.int .u64))), ("valuelen", (.typedef "size_t" (.int .u64))), ("flags", (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))])))) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "hd_get_table_entry" (PCMFnSpec.handed [(.ptr (.typedef "nghttp2_hd_context" (.anonStruct [("hd_table", (.typedef "nghttp2_hd_ringbuf" (.anonStruct [("buffer", (.ptr (.ptr (.typedef "nghttp2_hd_entry" (.structTy "nghttp2_hd_entry"))))), ("mask", (.typedef "size_t" (.int .u64))), ("first", (.typedef "size_t" (.int .u64))), ("len", (.typedef "size_t" (.int .u64)))]))), ("mem", (.ptr (.typedef "nghttp2_mem" (.anonStruct [("mem_user_data", (.ptr .void)), ("malloc", (.typedef "nghttp2_malloc" (.fnPtr (.ptr .void) [(.typedef "size_t" (.int .u64)), (.ptr .void)] false))), ("free", (.typedef "nghttp2_free" (.fnPtr .void [(.ptr .void), (.ptr .void)] false))), ("calloc", (.typedef "nghttp2_calloc" (.fnPtr (.ptr .void) [(.typedef "size_t" (.int .u64)), (.typedef "size_t" (.int .u64)), (.ptr .void)] false))), ("realloc", (.typedef "nghttp2_realloc" (.fnPtr (.ptr .void) [(.ptr .void), (.typedef "size_t" (.int .u64)), (.ptr .void)] false)))])))), ("hd_table_bufsize", (.typedef "size_t" (.int .u64))), ("hd_table_bufsize_max", (.typedef "size_t" (.int .u64))), ("next_seq", (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))), ("bad", (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))]))), (.typedef "size_t" (.int .u64))] false (.ptr (.const_ (.typedef "nghttp2_nv" (.anonStruct [("name", (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), ("value", (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), ("namelen", (.typedef "size_t" (.int .u64))), ("valuelen", (.typedef "size_t" (.int .u64))), ("flags", (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))])))) P0))
    (hfl0 : fieldLayout? prog.tags (.structTy "nghttp2_hd_deflater") "ctx" = some (0, (.typedef "nghttp2_hd_context" (.anonStruct [("hd_table", (.typedef "nghttp2_hd_ringbuf" (.anonStruct [("buffer", (.ptr (.ptr (.typedef "nghttp2_hd_entry" (.structTy "nghttp2_hd_entry"))))), ("mask", (.typedef "size_t" (.int .u64))), ("first", (.typedef "size_t" (.int .u64))), ("len", (.typedef "size_t" (.int .u64)))]))), ("mem", (.ptr (.typedef "nghttp2_mem" (.anonStruct [("mem_user_data", (.ptr .void)), ("malloc", (.typedef "nghttp2_malloc" (.fnPtr (.ptr .void) [(.typedef "size_t" (.int .u64)), (.ptr .void)] false))), ("free", (.typedef "nghttp2_free" (.fnPtr .void [(.ptr .void), (.ptr .void)] false))), ("calloc", (.typedef "nghttp2_calloc" (.fnPtr (.ptr .void) [(.typedef "size_t" (.int .u64)), (.typedef "size_t" (.int .u64)), (.ptr .void)] false))), ("realloc", (.typedef "nghttp2_realloc" (.fnPtr (.ptr .void) [(.ptr .void), (.typedef "size_t" (.int .u64)), (.ptr .void)] false)))])))), ("hd_table_bufsize", (.typedef "size_t" (.int .u64))), ("hd_table_bufsize_max", (.typedef "size_t" (.int .u64))), ("next_seq", (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))), ("bad", (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))])))) :
    PCMBodyValid prog cfg ext n "nghttp2_hd_deflate_get_table_entry" Nghttp2.Lib.Hd.hdTU_fn_nghttp2_hd_deflate_get_table_entry (nghttp2_hd_deflate_get_table_entry_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, _x1, gc0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  injection _ha1 with _ _hb1
  replace _hb1 := _hb1.symm
  subst _hb1
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `nghttp2_hd_deflate_hd`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `nghttp2_hd_deflate_hd2`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def nghttp2_hd_deflate_hd_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Nghttp2.Lib.Hd.hdTU_fn_nghttp2_hd_deflate_hd.params.map (·.ty)
  retTy := Nghttp2.Lib.Hd.hdTU_fn_nghttp2_hd_deflate_hd.retTy
  ghost := BlockId × Nat × BlockId × Nat × BitVec 64 × BlockId × Nat × BitVec 64 × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .int .u64 g.2.2.2.2.1, .ptr g.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.1 : Int)), .int .u64 g.2.2.2.2.2.2.2.1] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)), Val.int IntKind.u64 g.2.2.2.2.1,  Val.ptr g.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.1 : Int)), Val.int IntKind.u64 g.2.2.2.2.2.2.2.1]
  post := fun _ _ rv => ⌜PCMRetCanon Nghttp2.Lib.Hd.hdTU_fn_nghttp2_hd_deflate_hd.retTy rv⌝

theorem nghttp2_hd_deflate_hd_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "nghttp2_hd_deflate_hd" ++ prog.globalEnv).lookup "nghttp2_hd_deflate_hd2" = none)
    (hce0 : enumConst? prog.tags "nghttp2_hd_deflate_hd2" = none)
    (hcp0 : prog.fnProtos "nghttp2_hd_deflate_hd2" = some ((PCMFnSpec.handed [(.ptr (.typedef "nghttp2_hd_deflater" (.structTy "nghttp2_hd_deflater"))), (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))), (.typedef "size_t" (.int .u64)), (.ptr (.const_ (.typedef "nghttp2_nv" (.anonStruct [("name", (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), ("value", (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), ("namelen", (.typedef "size_t" (.int .u64))), ("valuelen", (.typedef "size_t" (.int .u64))), ("flags", (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))])))), (.typedef "size_t" (.int .u64))] false (.typedef "nghttp2_ssize" (.typedef "ptrdiff_t" (.int .i64))) P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "nghttp2_hd_deflater" (.structTy "nghttp2_hd_deflater"))), (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))), (.typedef "size_t" (.int .u64)), (.ptr (.const_ (.typedef "nghttp2_nv" (.anonStruct [("name", (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), ("value", (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), ("namelen", (.typedef "size_t" (.int .u64))), ("valuelen", (.typedef "size_t" (.int .u64))), ("flags", (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))])))), (.typedef "size_t" (.int .u64))] false (.typedef "nghttp2_ssize" (.typedef "ptrdiff_t" (.int .i64))) P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "nghttp2_hd_deflater" (.structTy "nghttp2_hd_deflater"))), (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))), (.typedef "size_t" (.int .u64)), (.ptr (.const_ (.typedef "nghttp2_nv" (.anonStruct [("name", (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), ("value", (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), ("namelen", (.typedef "size_t" (.int .u64))), ("valuelen", (.typedef "size_t" (.int .u64))), ("flags", (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))])))), (.typedef "size_t" (.int .u64))] false (.typedef "nghttp2_ssize" (.typedef "ptrdiff_t" (.int .i64))) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "nghttp2_hd_deflate_hd2" (PCMFnSpec.handed [(.ptr (.typedef "nghttp2_hd_deflater" (.structTy "nghttp2_hd_deflater"))), (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))), (.typedef "size_t" (.int .u64)), (.ptr (.const_ (.typedef "nghttp2_nv" (.anonStruct [("name", (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), ("value", (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), ("namelen", (.typedef "size_t" (.int .u64))), ("valuelen", (.typedef "size_t" (.int .u64))), ("flags", (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))])))), (.typedef "size_t" (.int .u64))] false (.typedef "nghttp2_ssize" (.typedef "ptrdiff_t" (.int .i64))) P0)) :
    PCMBodyValid prog cfg ext n "nghttp2_hd_deflate_hd" Nghttp2.Lib.Hd.hdTU_fn_nghttp2_hd_deflate_hd (nghttp2_hd_deflate_hd_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, _x2, b3, o3, _x4, gc0⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 heq
  injection heq with _ha3 heq
  injection heq with _ha4 _
  subst _ha0
  subst _ha1
  subst _ha3
  injection _ha2 with _ _hb2
  replace _hb2 := _hb2.symm
  subst _hb2
  injection _ha4 with _ _hb4
  replace _hb4 := _hb4.symm
  subst _hb4
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `nghttp2_hd_deflate_hd_vec`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `nghttp2_hd_deflate_hd_vec2`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def nghttp2_hd_deflate_hd_vec_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Nghttp2.Lib.Hd.hdTU_fn_nghttp2_hd_deflate_hd_vec.params.map (·.ty)
  retTy := Nghttp2.Lib.Hd.hdTU_fn_nghttp2_hd_deflate_hd_vec.retTy
  ghost := BlockId × Nat × BlockId × Nat × BitVec 64 × BlockId × Nat × BitVec 64 × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .int .u64 g.2.2.2.2.1, .ptr g.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.1 : Int)), .int .u64 g.2.2.2.2.2.2.2.1] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)), Val.int IntKind.u64 g.2.2.2.2.1,  Val.ptr g.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.1 : Int)), Val.int IntKind.u64 g.2.2.2.2.2.2.2.1]
  post := fun _ _ rv => ⌜PCMRetCanon Nghttp2.Lib.Hd.hdTU_fn_nghttp2_hd_deflate_hd_vec.retTy rv⌝

theorem nghttp2_hd_deflate_hd_vec_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "nghttp2_hd_deflate_hd_vec" ++ prog.globalEnv).lookup "nghttp2_hd_deflate_hd_vec2" = none)
    (hce0 : enumConst? prog.tags "nghttp2_hd_deflate_hd_vec2" = none)
    (hcp0 : prog.fnProtos "nghttp2_hd_deflate_hd_vec2" = some ((PCMFnSpec.handed [(.ptr (.typedef "nghttp2_hd_deflater" (.structTy "nghttp2_hd_deflater"))), (.ptr (.const_ (.typedef "nghttp2_vec" (.anonStruct [("base", (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), ("len", (.typedef "size_t" (.int .u64)))])))), (.typedef "size_t" (.int .u64)), (.ptr (.const_ (.typedef "nghttp2_nv" (.anonStruct [("name", (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), ("value", (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), ("namelen", (.typedef "size_t" (.int .u64))), ("valuelen", (.typedef "size_t" (.int .u64))), ("flags", (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))])))), (.typedef "size_t" (.int .u64))] false (.typedef "nghttp2_ssize" (.typedef "ptrdiff_t" (.int .i64))) P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "nghttp2_hd_deflater" (.structTy "nghttp2_hd_deflater"))), (.ptr (.const_ (.typedef "nghttp2_vec" (.anonStruct [("base", (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), ("len", (.typedef "size_t" (.int .u64)))])))), (.typedef "size_t" (.int .u64)), (.ptr (.const_ (.typedef "nghttp2_nv" (.anonStruct [("name", (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), ("value", (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), ("namelen", (.typedef "size_t" (.int .u64))), ("valuelen", (.typedef "size_t" (.int .u64))), ("flags", (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))])))), (.typedef "size_t" (.int .u64))] false (.typedef "nghttp2_ssize" (.typedef "ptrdiff_t" (.int .i64))) P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "nghttp2_hd_deflater" (.structTy "nghttp2_hd_deflater"))), (.ptr (.const_ (.typedef "nghttp2_vec" (.anonStruct [("base", (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), ("len", (.typedef "size_t" (.int .u64)))])))), (.typedef "size_t" (.int .u64)), (.ptr (.const_ (.typedef "nghttp2_nv" (.anonStruct [("name", (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), ("value", (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), ("namelen", (.typedef "size_t" (.int .u64))), ("valuelen", (.typedef "size_t" (.int .u64))), ("flags", (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))])))), (.typedef "size_t" (.int .u64))] false (.typedef "nghttp2_ssize" (.typedef "ptrdiff_t" (.int .i64))) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "nghttp2_hd_deflate_hd_vec2" (PCMFnSpec.handed [(.ptr (.typedef "nghttp2_hd_deflater" (.structTy "nghttp2_hd_deflater"))), (.ptr (.const_ (.typedef "nghttp2_vec" (.anonStruct [("base", (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), ("len", (.typedef "size_t" (.int .u64)))])))), (.typedef "size_t" (.int .u64)), (.ptr (.const_ (.typedef "nghttp2_nv" (.anonStruct [("name", (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), ("value", (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), ("namelen", (.typedef "size_t" (.int .u64))), ("valuelen", (.typedef "size_t" (.int .u64))), ("flags", (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))])))), (.typedef "size_t" (.int .u64))] false (.typedef "nghttp2_ssize" (.typedef "ptrdiff_t" (.int .i64))) P0)) :
    PCMBodyValid prog cfg ext n "nghttp2_hd_deflate_hd_vec" Nghttp2.Lib.Hd.hdTU_fn_nghttp2_hd_deflate_hd_vec (nghttp2_hd_deflate_hd_vec_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, _x2, b3, o3, _x4, gc0⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 heq
  injection heq with _ha3 heq
  injection heq with _ha4 _
  subst _ha0
  subst _ha1
  subst _ha3
  injection _ha2 with _ _hb2
  replace _hb2 := _hb2.symm
  subst _hb2
  injection _ha4 with _ _hb4
  replace _hb4 := _hb4.symm
  subst _hb4
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `nghttp2_hd_deflate_init`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `nghttp2_hd_deflate_init2`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def nghttp2_hd_deflate_init_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Nghttp2.Lib.Hd.hdTU_fn_nghttp2_hd_deflate_init.params.map (·.ty)
  retTy := Nghttp2.Lib.Hd.hdTU_fn_nghttp2_hd_deflate_init.retTy
  ghost := BlockId × Nat × BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)),  ofIntCast IntKind.u64   (if IntKind.i32.signed = true then    (BitVec.ofInt IntKind.i32.bits      ((if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 1).toInt       else (↑(BitVec.ofInt IntKind.i32.bits 1).toNat : Int)) *       2 ^        (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 12).toInt         else (↑(BitVec.ofInt IntKind.i32.bits 12).toNat : Int)).toNat)).toInt   else    (↑(BitVec.ofInt IntKind.i32.bits        ((if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 1).toInt         else (↑(BitVec.ofInt IntKind.i32.bits 1).toNat : Int)) *         2 ^          (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 12).toInt           else (↑(BitVec.ofInt IntKind.i32.bits 12).toNat : Int)).toNat)).toNat :     Int)),  Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Nghttp2.Lib.Hd.hdTU_fn_nghttp2_hd_deflate_init.retTy rv⌝

theorem nghttp2_hd_deflate_init_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "nghttp2_hd_deflate_init" ++ prog.globalEnv).lookup "nghttp2_hd_deflate_init2" = none)
    (hce0 : enumConst? prog.tags "nghttp2_hd_deflate_init2" = none)
    (hcp0 : prog.fnProtos "nghttp2_hd_deflate_init2" = some ((PCMFnSpec.handed [(.ptr (.typedef "nghttp2_hd_deflater" (.structTy "nghttp2_hd_deflater"))), (.typedef "size_t" (.int .u64)), (.ptr (.typedef "nghttp2_mem" (.anonStruct [("mem_user_data", (.ptr .void)), ("malloc", (.typedef "nghttp2_malloc" (.fnPtr (.ptr .void) [(.typedef "size_t" (.int .u64)), (.ptr .void)] false))), ("free", (.typedef "nghttp2_free" (.fnPtr .void [(.ptr .void), (.ptr .void)] false))), ("calloc", (.typedef "nghttp2_calloc" (.fnPtr (.ptr .void) [(.typedef "size_t" (.int .u64)), (.typedef "size_t" (.int .u64)), (.ptr .void)] false))), ("realloc", (.typedef "nghttp2_realloc" (.fnPtr (.ptr .void) [(.ptr .void), (.typedef "size_t" (.int .u64)), (.ptr .void)] false)))])))] false (.int .i32) P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "nghttp2_hd_deflater" (.structTy "nghttp2_hd_deflater"))), (.typedef "size_t" (.int .u64)), (.ptr (.typedef "nghttp2_mem" (.anonStruct [("mem_user_data", (.ptr .void)), ("malloc", (.typedef "nghttp2_malloc" (.fnPtr (.ptr .void) [(.typedef "size_t" (.int .u64)), (.ptr .void)] false))), ("free", (.typedef "nghttp2_free" (.fnPtr .void [(.ptr .void), (.ptr .void)] false))), ("calloc", (.typedef "nghttp2_calloc" (.fnPtr (.ptr .void) [(.typedef "size_t" (.int .u64)), (.typedef "size_t" (.int .u64)), (.ptr .void)] false))), ("realloc", (.typedef "nghttp2_realloc" (.fnPtr (.ptr .void) [(.ptr .void), (.typedef "size_t" (.int .u64)), (.ptr .void)] false)))])))] false (.int .i32) P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "nghttp2_hd_deflater" (.structTy "nghttp2_hd_deflater"))), (.typedef "size_t" (.int .u64)), (.ptr (.typedef "nghttp2_mem" (.anonStruct [("mem_user_data", (.ptr .void)), ("malloc", (.typedef "nghttp2_malloc" (.fnPtr (.ptr .void) [(.typedef "size_t" (.int .u64)), (.ptr .void)] false))), ("free", (.typedef "nghttp2_free" (.fnPtr .void [(.ptr .void), (.ptr .void)] false))), ("calloc", (.typedef "nghttp2_calloc" (.fnPtr (.ptr .void) [(.typedef "size_t" (.int .u64)), (.typedef "size_t" (.int .u64)), (.ptr .void)] false))), ("realloc", (.typedef "nghttp2_realloc" (.fnPtr (.ptr .void) [(.ptr .void), (.typedef "size_t" (.int .u64)), (.ptr .void)] false)))])))] false (.int .i32) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "nghttp2_hd_deflate_init2" (PCMFnSpec.handed [(.ptr (.typedef "nghttp2_hd_deflater" (.structTy "nghttp2_hd_deflater"))), (.typedef "size_t" (.int .u64)), (.ptr (.typedef "nghttp2_mem" (.anonStruct [("mem_user_data", (.ptr .void)), ("malloc", (.typedef "nghttp2_malloc" (.fnPtr (.ptr .void) [(.typedef "size_t" (.int .u64)), (.ptr .void)] false))), ("free", (.typedef "nghttp2_free" (.fnPtr .void [(.ptr .void), (.ptr .void)] false))), ("calloc", (.typedef "nghttp2_calloc" (.fnPtr (.ptr .void) [(.typedef "size_t" (.int .u64)), (.typedef "size_t" (.int .u64)), (.ptr .void)] false))), ("realloc", (.typedef "nghttp2_realloc" (.fnPtr (.ptr .void) [(.ptr .void), (.typedef "size_t" (.int .u64)), (.ptr .void)] false)))])))] false (.int .i32) P0)) :
    PCMBodyValid prog cfg ext n "nghttp2_hd_deflate_init" Nghttp2.Lib.Hd.hdTU_fn_nghttp2_hd_deflate_init (nghttp2_hd_deflate_init_inferred_spec prog.tags P0) := by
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

/-- `nghttp2_hd_deflate_new`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `nghttp2_hd_deflate_new2`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def nghttp2_hd_deflate_new_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Nghttp2.Lib.Hd.hdTU_fn_nghttp2_hd_deflate_new.params.map (·.ty)
  retTy := Nghttp2.Lib.Hd.hdTU_fn_nghttp2_hd_deflate_new.retTy
  ghost := BlockId × Nat × BitVec 64 × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .u64 g.2.2.1] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.int IntKind.u64 g.2.2.1, Val.null]
  post := fun _ _ rv => ⌜PCMRetCanon Nghttp2.Lib.Hd.hdTU_fn_nghttp2_hd_deflate_new.retTy rv⌝

theorem nghttp2_hd_deflate_new_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "nghttp2_hd_deflate_new" ++ prog.globalEnv).lookup "nghttp2_hd_deflate_new2" = none)
    (hce0 : enumConst? prog.tags "nghttp2_hd_deflate_new2" = none)
    (hcp0 : prog.fnProtos "nghttp2_hd_deflate_new2" = some ((PCMFnSpec.handed [(.ptr (.ptr (.typedef "nghttp2_hd_deflater" (.structTy "nghttp2_hd_deflater")))), (.typedef "size_t" (.int .u64)), (.ptr (.typedef "nghttp2_mem" (.anonStruct [("mem_user_data", (.ptr .void)), ("malloc", (.typedef "nghttp2_malloc" (.fnPtr (.ptr .void) [(.typedef "size_t" (.int .u64)), (.ptr .void)] false))), ("free", (.typedef "nghttp2_free" (.fnPtr .void [(.ptr .void), (.ptr .void)] false))), ("calloc", (.typedef "nghttp2_calloc" (.fnPtr (.ptr .void) [(.typedef "size_t" (.int .u64)), (.typedef "size_t" (.int .u64)), (.ptr .void)] false))), ("realloc", (.typedef "nghttp2_realloc" (.fnPtr (.ptr .void) [(.ptr .void), (.typedef "size_t" (.int .u64)), (.ptr .void)] false)))])))] false (.int .i32) P0).retTy, (PCMFnSpec.handed [(.ptr (.ptr (.typedef "nghttp2_hd_deflater" (.structTy "nghttp2_hd_deflater")))), (.typedef "size_t" (.int .u64)), (.ptr (.typedef "nghttp2_mem" (.anonStruct [("mem_user_data", (.ptr .void)), ("malloc", (.typedef "nghttp2_malloc" (.fnPtr (.ptr .void) [(.typedef "size_t" (.int .u64)), (.ptr .void)] false))), ("free", (.typedef "nghttp2_free" (.fnPtr .void [(.ptr .void), (.ptr .void)] false))), ("calloc", (.typedef "nghttp2_calloc" (.fnPtr (.ptr .void) [(.typedef "size_t" (.int .u64)), (.typedef "size_t" (.int .u64)), (.ptr .void)] false))), ("realloc", (.typedef "nghttp2_realloc" (.fnPtr (.ptr .void) [(.ptr .void), (.typedef "size_t" (.int .u64)), (.ptr .void)] false)))])))] false (.int .i32) P0).paramTys, (PCMFnSpec.handed [(.ptr (.ptr (.typedef "nghttp2_hd_deflater" (.structTy "nghttp2_hd_deflater")))), (.typedef "size_t" (.int .u64)), (.ptr (.typedef "nghttp2_mem" (.anonStruct [("mem_user_data", (.ptr .void)), ("malloc", (.typedef "nghttp2_malloc" (.fnPtr (.ptr .void) [(.typedef "size_t" (.int .u64)), (.ptr .void)] false))), ("free", (.typedef "nghttp2_free" (.fnPtr .void [(.ptr .void), (.ptr .void)] false))), ("calloc", (.typedef "nghttp2_calloc" (.fnPtr (.ptr .void) [(.typedef "size_t" (.int .u64)), (.typedef "size_t" (.int .u64)), (.ptr .void)] false))), ("realloc", (.typedef "nghttp2_realloc" (.fnPtr (.ptr .void) [(.ptr .void), (.typedef "size_t" (.int .u64)), (.ptr .void)] false)))])))] false (.int .i32) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "nghttp2_hd_deflate_new2" (PCMFnSpec.handed [(.ptr (.ptr (.typedef "nghttp2_hd_deflater" (.structTy "nghttp2_hd_deflater")))), (.typedef "size_t" (.int .u64)), (.ptr (.typedef "nghttp2_mem" (.anonStruct [("mem_user_data", (.ptr .void)), ("malloc", (.typedef "nghttp2_malloc" (.fnPtr (.ptr .void) [(.typedef "size_t" (.int .u64)), (.ptr .void)] false))), ("free", (.typedef "nghttp2_free" (.fnPtr .void [(.ptr .void), (.ptr .void)] false))), ("calloc", (.typedef "nghttp2_calloc" (.fnPtr (.ptr .void) [(.typedef "size_t" (.int .u64)), (.typedef "size_t" (.int .u64)), (.ptr .void)] false))), ("realloc", (.typedef "nghttp2_realloc" (.fnPtr (.ptr .void) [(.ptr .void), (.typedef "size_t" (.int .u64)), (.ptr .void)] false)))])))] false (.int .i32) P0)) :
    PCMBodyValid prog cfg ext n "nghttp2_hd_deflate_new" Nghttp2.Lib.Hd.hdTU_fn_nghttp2_hd_deflate_new (nghttp2_hd_deflate_new_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, _x1, gc0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  injection _ha1 with _ _hb1
  replace _hb1 := _hb1.symm
  subst _hb1
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `nghttp2_hd_emit_indname_block`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `emit_indname_block`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def nghttp2_hd_emit_indname_block_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Nghttp2.Lib.Hd.hdTU_fn_nghttp2_hd_emit_indname_block.params.map (·.ty)
  retTy := Nghttp2.Lib.Hd.hdTU_fn_nghttp2_hd_emit_indname_block.retTy
  ghost := BlockId × Nat × BitVec 64 × BlockId × Nat × BitVec 32 × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .u64 g.2.2.1, .ptr g.2.2.2.1 (Int64.ofInt (g.2.2.2.2.1 : Int)), .int .i32 g.2.2.2.2.2.1] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.int IntKind.u64 g.2.2.1, Val.ptr g.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.1 : Int)),  Val.int IntKind.i32 g.2.2.2.2.2.1]
  post := fun _ _ rv => ⌜PCMRetCanon Nghttp2.Lib.Hd.hdTU_fn_nghttp2_hd_emit_indname_block.retTy rv⌝

theorem nghttp2_hd_emit_indname_block_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "nghttp2_hd_emit_indname_block" ++ prog.globalEnv).lookup "emit_indname_block" = none)
    (hce0 : enumConst? prog.tags "emit_indname_block" = none)
    (hcp0 : prog.fnProtos "emit_indname_block" = some ((PCMFnSpec.handed [(.ptr (.typedef "nghttp2_bufs" (.anonStruct [("head", (.ptr (.typedef "nghttp2_buf_chain" (.structTy "nghttp2_buf_chain")))), ("cur", (.ptr (.typedef "nghttp2_buf_chain" (.structTy "nghttp2_buf_chain")))), ("mem", (.ptr (.typedef "nghttp2_mem" (.anonStruct [("mem_user_data", (.ptr .void)), ("malloc", (.typedef "nghttp2_malloc" (.fnPtr (.ptr .void) [(.typedef "size_t" (.int .u64)), (.ptr .void)] false))), ("free", (.typedef "nghttp2_free" (.fnPtr .void [(.ptr .void), (.ptr .void)] false))), ("calloc", (.typedef "nghttp2_calloc" (.fnPtr (.ptr .void) [(.typedef "size_t" (.int .u64)), (.typedef "size_t" (.int .u64)), (.ptr .void)] false))), ("realloc", (.typedef "nghttp2_realloc" (.fnPtr (.ptr .void) [(.ptr .void), (.typedef "size_t" (.int .u64)), (.ptr .void)] false)))])))), ("chunk_length", (.typedef "size_t" (.int .u64))), ("max_chunk", (.typedef "size_t" (.int .u64))), ("chunk_used", (.typedef "size_t" (.int .u64))), ("chunk_keep", (.typedef "size_t" (.int .u64))), ("offset", (.typedef "size_t" (.int .u64)))]))), (.typedef "size_t" (.int .u64)), (.ptr (.const_ (.typedef "nghttp2_nv" (.anonStruct [("name", (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), ("value", (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), ("namelen", (.typedef "size_t" (.int .u64))), ("valuelen", (.typedef "size_t" (.int .u64))), ("flags", (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))])))), (.int .i32)] false (.int .i32) P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "nghttp2_bufs" (.anonStruct [("head", (.ptr (.typedef "nghttp2_buf_chain" (.structTy "nghttp2_buf_chain")))), ("cur", (.ptr (.typedef "nghttp2_buf_chain" (.structTy "nghttp2_buf_chain")))), ("mem", (.ptr (.typedef "nghttp2_mem" (.anonStruct [("mem_user_data", (.ptr .void)), ("malloc", (.typedef "nghttp2_malloc" (.fnPtr (.ptr .void) [(.typedef "size_t" (.int .u64)), (.ptr .void)] false))), ("free", (.typedef "nghttp2_free" (.fnPtr .void [(.ptr .void), (.ptr .void)] false))), ("calloc", (.typedef "nghttp2_calloc" (.fnPtr (.ptr .void) [(.typedef "size_t" (.int .u64)), (.typedef "size_t" (.int .u64)), (.ptr .void)] false))), ("realloc", (.typedef "nghttp2_realloc" (.fnPtr (.ptr .void) [(.ptr .void), (.typedef "size_t" (.int .u64)), (.ptr .void)] false)))])))), ("chunk_length", (.typedef "size_t" (.int .u64))), ("max_chunk", (.typedef "size_t" (.int .u64))), ("chunk_used", (.typedef "size_t" (.int .u64))), ("chunk_keep", (.typedef "size_t" (.int .u64))), ("offset", (.typedef "size_t" (.int .u64)))]))), (.typedef "size_t" (.int .u64)), (.ptr (.const_ (.typedef "nghttp2_nv" (.anonStruct [("name", (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), ("value", (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), ("namelen", (.typedef "size_t" (.int .u64))), ("valuelen", (.typedef "size_t" (.int .u64))), ("flags", (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))])))), (.int .i32)] false (.int .i32) P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "nghttp2_bufs" (.anonStruct [("head", (.ptr (.typedef "nghttp2_buf_chain" (.structTy "nghttp2_buf_chain")))), ("cur", (.ptr (.typedef "nghttp2_buf_chain" (.structTy "nghttp2_buf_chain")))), ("mem", (.ptr (.typedef "nghttp2_mem" (.anonStruct [("mem_user_data", (.ptr .void)), ("malloc", (.typedef "nghttp2_malloc" (.fnPtr (.ptr .void) [(.typedef "size_t" (.int .u64)), (.ptr .void)] false))), ("free", (.typedef "nghttp2_free" (.fnPtr .void [(.ptr .void), (.ptr .void)] false))), ("calloc", (.typedef "nghttp2_calloc" (.fnPtr (.ptr .void) [(.typedef "size_t" (.int .u64)), (.typedef "size_t" (.int .u64)), (.ptr .void)] false))), ("realloc", (.typedef "nghttp2_realloc" (.fnPtr (.ptr .void) [(.ptr .void), (.typedef "size_t" (.int .u64)), (.ptr .void)] false)))])))), ("chunk_length", (.typedef "size_t" (.int .u64))), ("max_chunk", (.typedef "size_t" (.int .u64))), ("chunk_used", (.typedef "size_t" (.int .u64))), ("chunk_keep", (.typedef "size_t" (.int .u64))), ("offset", (.typedef "size_t" (.int .u64)))]))), (.typedef "size_t" (.int .u64)), (.ptr (.const_ (.typedef "nghttp2_nv" (.anonStruct [("name", (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), ("value", (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), ("namelen", (.typedef "size_t" (.int .u64))), ("valuelen", (.typedef "size_t" (.int .u64))), ("flags", (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))])))), (.int .i32)] false (.int .i32) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "emit_indname_block" (PCMFnSpec.handed [(.ptr (.typedef "nghttp2_bufs" (.anonStruct [("head", (.ptr (.typedef "nghttp2_buf_chain" (.structTy "nghttp2_buf_chain")))), ("cur", (.ptr (.typedef "nghttp2_buf_chain" (.structTy "nghttp2_buf_chain")))), ("mem", (.ptr (.typedef "nghttp2_mem" (.anonStruct [("mem_user_data", (.ptr .void)), ("malloc", (.typedef "nghttp2_malloc" (.fnPtr (.ptr .void) [(.typedef "size_t" (.int .u64)), (.ptr .void)] false))), ("free", (.typedef "nghttp2_free" (.fnPtr .void [(.ptr .void), (.ptr .void)] false))), ("calloc", (.typedef "nghttp2_calloc" (.fnPtr (.ptr .void) [(.typedef "size_t" (.int .u64)), (.typedef "size_t" (.int .u64)), (.ptr .void)] false))), ("realloc", (.typedef "nghttp2_realloc" (.fnPtr (.ptr .void) [(.ptr .void), (.typedef "size_t" (.int .u64)), (.ptr .void)] false)))])))), ("chunk_length", (.typedef "size_t" (.int .u64))), ("max_chunk", (.typedef "size_t" (.int .u64))), ("chunk_used", (.typedef "size_t" (.int .u64))), ("chunk_keep", (.typedef "size_t" (.int .u64))), ("offset", (.typedef "size_t" (.int .u64)))]))), (.typedef "size_t" (.int .u64)), (.ptr (.const_ (.typedef "nghttp2_nv" (.anonStruct [("name", (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), ("value", (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), ("namelen", (.typedef "size_t" (.int .u64))), ("valuelen", (.typedef "size_t" (.int .u64))), ("flags", (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))])))), (.int .i32)] false (.int .i32) P0)) :
    PCMBodyValid prog cfg ext n "nghttp2_hd_emit_indname_block" Nghttp2.Lib.Hd.hdTU_fn_nghttp2_hd_emit_indname_block (nghttp2_hd_emit_indname_block_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, _x1, b2, o2, _x3, gc0⟩
  have ⟨⟨heq, _hlim0, _hlim1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 heq
  injection heq with _ha3 _
  subst _ha0
  subst _ha2
  injection _ha1 with _ _hb1
  replace _hb1 := _hb1.symm
  subst _hb1
  injection _ha3 with _ _hb3
  replace _hb3 := _hb3.symm
  subst _hb3
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `nghttp2_hd_emit_newname_block`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `emit_newname_block`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def nghttp2_hd_emit_newname_block_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Nghttp2.Lib.Hd.hdTU_fn_nghttp2_hd_emit_newname_block.params.map (·.ty)
  retTy := Nghttp2.Lib.Hd.hdTU_fn_nghttp2_hd_emit_newname_block.retTy
  ghost := BlockId × Nat × BlockId × Nat × BitVec 32 × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .int .i32 g.2.2.2.2.1] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)), Val.int IntKind.i32 g.2.2.2.2.1]
  post := fun _ _ rv => ⌜PCMRetCanon Nghttp2.Lib.Hd.hdTU_fn_nghttp2_hd_emit_newname_block.retTy rv⌝

theorem nghttp2_hd_emit_newname_block_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "nghttp2_hd_emit_newname_block" ++ prog.globalEnv).lookup "emit_newname_block" = none)
    (hce0 : enumConst? prog.tags "emit_newname_block" = none)
    (hcp0 : prog.fnProtos "emit_newname_block" = some ((PCMFnSpec.handed [(.ptr (.typedef "nghttp2_bufs" (.anonStruct [("head", (.ptr (.typedef "nghttp2_buf_chain" (.structTy "nghttp2_buf_chain")))), ("cur", (.ptr (.typedef "nghttp2_buf_chain" (.structTy "nghttp2_buf_chain")))), ("mem", (.ptr (.typedef "nghttp2_mem" (.anonStruct [("mem_user_data", (.ptr .void)), ("malloc", (.typedef "nghttp2_malloc" (.fnPtr (.ptr .void) [(.typedef "size_t" (.int .u64)), (.ptr .void)] false))), ("free", (.typedef "nghttp2_free" (.fnPtr .void [(.ptr .void), (.ptr .void)] false))), ("calloc", (.typedef "nghttp2_calloc" (.fnPtr (.ptr .void) [(.typedef "size_t" (.int .u64)), (.typedef "size_t" (.int .u64)), (.ptr .void)] false))), ("realloc", (.typedef "nghttp2_realloc" (.fnPtr (.ptr .void) [(.ptr .void), (.typedef "size_t" (.int .u64)), (.ptr .void)] false)))])))), ("chunk_length", (.typedef "size_t" (.int .u64))), ("max_chunk", (.typedef "size_t" (.int .u64))), ("chunk_used", (.typedef "size_t" (.int .u64))), ("chunk_keep", (.typedef "size_t" (.int .u64))), ("offset", (.typedef "size_t" (.int .u64)))]))), (.ptr (.const_ (.typedef "nghttp2_nv" (.anonStruct [("name", (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), ("value", (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), ("namelen", (.typedef "size_t" (.int .u64))), ("valuelen", (.typedef "size_t" (.int .u64))), ("flags", (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))])))), (.int .i32)] false (.int .i32) P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "nghttp2_bufs" (.anonStruct [("head", (.ptr (.typedef "nghttp2_buf_chain" (.structTy "nghttp2_buf_chain")))), ("cur", (.ptr (.typedef "nghttp2_buf_chain" (.structTy "nghttp2_buf_chain")))), ("mem", (.ptr (.typedef "nghttp2_mem" (.anonStruct [("mem_user_data", (.ptr .void)), ("malloc", (.typedef "nghttp2_malloc" (.fnPtr (.ptr .void) [(.typedef "size_t" (.int .u64)), (.ptr .void)] false))), ("free", (.typedef "nghttp2_free" (.fnPtr .void [(.ptr .void), (.ptr .void)] false))), ("calloc", (.typedef "nghttp2_calloc" (.fnPtr (.ptr .void) [(.typedef "size_t" (.int .u64)), (.typedef "size_t" (.int .u64)), (.ptr .void)] false))), ("realloc", (.typedef "nghttp2_realloc" (.fnPtr (.ptr .void) [(.ptr .void), (.typedef "size_t" (.int .u64)), (.ptr .void)] false)))])))), ("chunk_length", (.typedef "size_t" (.int .u64))), ("max_chunk", (.typedef "size_t" (.int .u64))), ("chunk_used", (.typedef "size_t" (.int .u64))), ("chunk_keep", (.typedef "size_t" (.int .u64))), ("offset", (.typedef "size_t" (.int .u64)))]))), (.ptr (.const_ (.typedef "nghttp2_nv" (.anonStruct [("name", (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), ("value", (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), ("namelen", (.typedef "size_t" (.int .u64))), ("valuelen", (.typedef "size_t" (.int .u64))), ("flags", (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))])))), (.int .i32)] false (.int .i32) P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "nghttp2_bufs" (.anonStruct [("head", (.ptr (.typedef "nghttp2_buf_chain" (.structTy "nghttp2_buf_chain")))), ("cur", (.ptr (.typedef "nghttp2_buf_chain" (.structTy "nghttp2_buf_chain")))), ("mem", (.ptr (.typedef "nghttp2_mem" (.anonStruct [("mem_user_data", (.ptr .void)), ("malloc", (.typedef "nghttp2_malloc" (.fnPtr (.ptr .void) [(.typedef "size_t" (.int .u64)), (.ptr .void)] false))), ("free", (.typedef "nghttp2_free" (.fnPtr .void [(.ptr .void), (.ptr .void)] false))), ("calloc", (.typedef "nghttp2_calloc" (.fnPtr (.ptr .void) [(.typedef "size_t" (.int .u64)), (.typedef "size_t" (.int .u64)), (.ptr .void)] false))), ("realloc", (.typedef "nghttp2_realloc" (.fnPtr (.ptr .void) [(.ptr .void), (.typedef "size_t" (.int .u64)), (.ptr .void)] false)))])))), ("chunk_length", (.typedef "size_t" (.int .u64))), ("max_chunk", (.typedef "size_t" (.int .u64))), ("chunk_used", (.typedef "size_t" (.int .u64))), ("chunk_keep", (.typedef "size_t" (.int .u64))), ("offset", (.typedef "size_t" (.int .u64)))]))), (.ptr (.const_ (.typedef "nghttp2_nv" (.anonStruct [("name", (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), ("value", (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), ("namelen", (.typedef "size_t" (.int .u64))), ("valuelen", (.typedef "size_t" (.int .u64))), ("flags", (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))])))), (.int .i32)] false (.int .i32) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "emit_newname_block" (PCMFnSpec.handed [(.ptr (.typedef "nghttp2_bufs" (.anonStruct [("head", (.ptr (.typedef "nghttp2_buf_chain" (.structTy "nghttp2_buf_chain")))), ("cur", (.ptr (.typedef "nghttp2_buf_chain" (.structTy "nghttp2_buf_chain")))), ("mem", (.ptr (.typedef "nghttp2_mem" (.anonStruct [("mem_user_data", (.ptr .void)), ("malloc", (.typedef "nghttp2_malloc" (.fnPtr (.ptr .void) [(.typedef "size_t" (.int .u64)), (.ptr .void)] false))), ("free", (.typedef "nghttp2_free" (.fnPtr .void [(.ptr .void), (.ptr .void)] false))), ("calloc", (.typedef "nghttp2_calloc" (.fnPtr (.ptr .void) [(.typedef "size_t" (.int .u64)), (.typedef "size_t" (.int .u64)), (.ptr .void)] false))), ("realloc", (.typedef "nghttp2_realloc" (.fnPtr (.ptr .void) [(.ptr .void), (.typedef "size_t" (.int .u64)), (.ptr .void)] false)))])))), ("chunk_length", (.typedef "size_t" (.int .u64))), ("max_chunk", (.typedef "size_t" (.int .u64))), ("chunk_used", (.typedef "size_t" (.int .u64))), ("chunk_keep", (.typedef "size_t" (.int .u64))), ("offset", (.typedef "size_t" (.int .u64)))]))), (.ptr (.const_ (.typedef "nghttp2_nv" (.anonStruct [("name", (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), ("value", (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), ("namelen", (.typedef "size_t" (.int .u64))), ("valuelen", (.typedef "size_t" (.int .u64))), ("flags", (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))])))), (.int .i32)] false (.int .i32) P0)) :
    PCMBodyValid prog cfg ext n "nghttp2_hd_emit_newname_block" Nghttp2.Lib.Hd.hdTU_fn_nghttp2_hd_emit_newname_block (nghttp2_hd_emit_newname_block_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, _x2, gc0⟩
  have ⟨⟨heq, _hlim0, _hlim1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 _
  subst _ha0
  subst _ha1
  injection _ha2 with _ _hb2
  replace _hb2 := _hb2.symm
  subst _hb2
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `nghttp2_hd_emit_table_size`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `emit_table_size`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def nghttp2_hd_emit_table_size_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Nghttp2.Lib.Hd.hdTU_fn_nghttp2_hd_emit_table_size.params.map (·.ty)
  retTy := Nghttp2.Lib.Hd.hdTU_fn_nghttp2_hd_emit_table_size.retTy
  ghost := BlockId × Nat × BitVec 64 × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .u64 g.2.2.1] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.int IntKind.u64 g.2.2.1]
  post := fun _ _ rv => ⌜PCMRetCanon Nghttp2.Lib.Hd.hdTU_fn_nghttp2_hd_emit_table_size.retTy rv⌝

theorem nghttp2_hd_emit_table_size_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "nghttp2_hd_emit_table_size" ++ prog.globalEnv).lookup "emit_table_size" = none)
    (hce0 : enumConst? prog.tags "emit_table_size" = none)
    (hcp0 : prog.fnProtos "emit_table_size" = some ((PCMFnSpec.handed [(.ptr (.typedef "nghttp2_bufs" (.anonStruct [("head", (.ptr (.typedef "nghttp2_buf_chain" (.structTy "nghttp2_buf_chain")))), ("cur", (.ptr (.typedef "nghttp2_buf_chain" (.structTy "nghttp2_buf_chain")))), ("mem", (.ptr (.typedef "nghttp2_mem" (.anonStruct [("mem_user_data", (.ptr .void)), ("malloc", (.typedef "nghttp2_malloc" (.fnPtr (.ptr .void) [(.typedef "size_t" (.int .u64)), (.ptr .void)] false))), ("free", (.typedef "nghttp2_free" (.fnPtr .void [(.ptr .void), (.ptr .void)] false))), ("calloc", (.typedef "nghttp2_calloc" (.fnPtr (.ptr .void) [(.typedef "size_t" (.int .u64)), (.typedef "size_t" (.int .u64)), (.ptr .void)] false))), ("realloc", (.typedef "nghttp2_realloc" (.fnPtr (.ptr .void) [(.ptr .void), (.typedef "size_t" (.int .u64)), (.ptr .void)] false)))])))), ("chunk_length", (.typedef "size_t" (.int .u64))), ("max_chunk", (.typedef "size_t" (.int .u64))), ("chunk_used", (.typedef "size_t" (.int .u64))), ("chunk_keep", (.typedef "size_t" (.int .u64))), ("offset", (.typedef "size_t" (.int .u64)))]))), (.typedef "size_t" (.int .u64))] false (.int .i32) P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "nghttp2_bufs" (.anonStruct [("head", (.ptr (.typedef "nghttp2_buf_chain" (.structTy "nghttp2_buf_chain")))), ("cur", (.ptr (.typedef "nghttp2_buf_chain" (.structTy "nghttp2_buf_chain")))), ("mem", (.ptr (.typedef "nghttp2_mem" (.anonStruct [("mem_user_data", (.ptr .void)), ("malloc", (.typedef "nghttp2_malloc" (.fnPtr (.ptr .void) [(.typedef "size_t" (.int .u64)), (.ptr .void)] false))), ("free", (.typedef "nghttp2_free" (.fnPtr .void [(.ptr .void), (.ptr .void)] false))), ("calloc", (.typedef "nghttp2_calloc" (.fnPtr (.ptr .void) [(.typedef "size_t" (.int .u64)), (.typedef "size_t" (.int .u64)), (.ptr .void)] false))), ("realloc", (.typedef "nghttp2_realloc" (.fnPtr (.ptr .void) [(.ptr .void), (.typedef "size_t" (.int .u64)), (.ptr .void)] false)))])))), ("chunk_length", (.typedef "size_t" (.int .u64))), ("max_chunk", (.typedef "size_t" (.int .u64))), ("chunk_used", (.typedef "size_t" (.int .u64))), ("chunk_keep", (.typedef "size_t" (.int .u64))), ("offset", (.typedef "size_t" (.int .u64)))]))), (.typedef "size_t" (.int .u64))] false (.int .i32) P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "nghttp2_bufs" (.anonStruct [("head", (.ptr (.typedef "nghttp2_buf_chain" (.structTy "nghttp2_buf_chain")))), ("cur", (.ptr (.typedef "nghttp2_buf_chain" (.structTy "nghttp2_buf_chain")))), ("mem", (.ptr (.typedef "nghttp2_mem" (.anonStruct [("mem_user_data", (.ptr .void)), ("malloc", (.typedef "nghttp2_malloc" (.fnPtr (.ptr .void) [(.typedef "size_t" (.int .u64)), (.ptr .void)] false))), ("free", (.typedef "nghttp2_free" (.fnPtr .void [(.ptr .void), (.ptr .void)] false))), ("calloc", (.typedef "nghttp2_calloc" (.fnPtr (.ptr .void) [(.typedef "size_t" (.int .u64)), (.typedef "size_t" (.int .u64)), (.ptr .void)] false))), ("realloc", (.typedef "nghttp2_realloc" (.fnPtr (.ptr .void) [(.ptr .void), (.typedef "size_t" (.int .u64)), (.ptr .void)] false)))])))), ("chunk_length", (.typedef "size_t" (.int .u64))), ("max_chunk", (.typedef "size_t" (.int .u64))), ("chunk_used", (.typedef "size_t" (.int .u64))), ("chunk_keep", (.typedef "size_t" (.int .u64))), ("offset", (.typedef "size_t" (.int .u64)))]))), (.typedef "size_t" (.int .u64))] false (.int .i32) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "emit_table_size" (PCMFnSpec.handed [(.ptr (.typedef "nghttp2_bufs" (.anonStruct [("head", (.ptr (.typedef "nghttp2_buf_chain" (.structTy "nghttp2_buf_chain")))), ("cur", (.ptr (.typedef "nghttp2_buf_chain" (.structTy "nghttp2_buf_chain")))), ("mem", (.ptr (.typedef "nghttp2_mem" (.anonStruct [("mem_user_data", (.ptr .void)), ("malloc", (.typedef "nghttp2_malloc" (.fnPtr (.ptr .void) [(.typedef "size_t" (.int .u64)), (.ptr .void)] false))), ("free", (.typedef "nghttp2_free" (.fnPtr .void [(.ptr .void), (.ptr .void)] false))), ("calloc", (.typedef "nghttp2_calloc" (.fnPtr (.ptr .void) [(.typedef "size_t" (.int .u64)), (.typedef "size_t" (.int .u64)), (.ptr .void)] false))), ("realloc", (.typedef "nghttp2_realloc" (.fnPtr (.ptr .void) [(.ptr .void), (.typedef "size_t" (.int .u64)), (.ptr .void)] false)))])))), ("chunk_length", (.typedef "size_t" (.int .u64))), ("max_chunk", (.typedef "size_t" (.int .u64))), ("chunk_used", (.typedef "size_t" (.int .u64))), ("chunk_keep", (.typedef "size_t" (.int .u64))), ("offset", (.typedef "size_t" (.int .u64)))]))), (.typedef "size_t" (.int .u64))] false (.int .i32) P0)) :
    PCMBodyValid prog cfg ext n "nghttp2_hd_emit_table_size" Nghttp2.Lib.Hd.hdTU_fn_nghttp2_hd_emit_table_size (nghttp2_hd_emit_table_size_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, _x1, gc0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  injection _ha1 with _ _hb1
  replace _hb1 := _hb1.symm
  subst _hb1
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `nghttp2_hd_entry_free`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `nghttp2_rcbuf_decref`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def nghttp2_hd_entry_free_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Nghttp2.Lib.Hd.hdTU_fn_nghttp2_hd_entry_free.params.map (·.ty)
  retTy := Nghttp2.Lib.Hd.hdTU_fn_nghttp2_hd_entry_free.retTy
  ghost := BlockId × Nat × Frac × Val × Val × G0 × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 8 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.ptr (.typedef "nghttp2_rcbuf" (.structTy "nghttp2_rcbuf"))) g.2.2.2.1 ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.1 (.ptr (.typedef "nghttp2_rcbuf" (.structTy "nghttp2_rcbuf"))) g.2.2.2.2.1 ∗
    P0 g.2.2.2.2.2.1 [g.2.2.2.2.1] ∗
    P0 g.2.2.2.2.2.2 [g.2.2.2.1]
  post := fun g _ rv =>
    ⌜PCMRetCanon Nghttp2.Lib.Hd.hdTU_fn_nghttp2_hd_entry_free.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.ptr (.typedef "nghttp2_rcbuf" (.structTy "nghttp2_rcbuf"))) g.2.2.2.1 ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.1 (.ptr (.typedef "nghttp2_rcbuf" (.structTy "nghttp2_rcbuf"))) g.2.2.2.2.1

theorem nghttp2_hd_entry_free_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "nghttp2_hd_entry_free" ++ prog.globalEnv).lookup "nghttp2_rcbuf_decref" = none)
    (hce0 : enumConst? prog.tags "nghttp2_rcbuf_decref" = none)
    (hcp0 : prog.fnProtos "nghttp2_rcbuf_decref" = some ((PCMFnSpec.handed [(.ptr (.typedef "nghttp2_rcbuf" (.structTy "nghttp2_rcbuf")))] false .void P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "nghttp2_rcbuf" (.structTy "nghttp2_rcbuf")))] false .void P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "nghttp2_rcbuf" (.structTy "nghttp2_rcbuf")))] false .void P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "nghttp2_rcbuf_decref" (PCMFnSpec.handed [(.ptr (.typedef "nghttp2_rcbuf" (.structTy "nghttp2_rcbuf")))] false .void P0))
    (hfl0 : fieldLayout? prog.tags (.structTy "nghttp2_hd_entry") "nv" = some (0, (.typedef "nghttp2_hd_nv" (.anonStruct [("name", (.ptr (.typedef "nghttp2_rcbuf" (.structTy "nghttp2_rcbuf")))), ("value", (.ptr (.typedef "nghttp2_rcbuf" (.structTy "nghttp2_rcbuf")))), ("token", (.typedef "int32_t" (.typedef "__int32_t" (.int .i32)))), ("flags", (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))]))))
    (hfl1 : fieldLayout? prog.tags (.anonStruct [("name", (.ptr (.typedef "nghttp2_rcbuf" (.structTy "nghttp2_rcbuf")))), ("value", (.ptr (.typedef "nghttp2_rcbuf" (.structTy "nghttp2_rcbuf")))), ("token", (.typedef "int32_t" (.typedef "__int32_t" (.int .i32)))), ("flags", (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))]) "value" = some (8, (.ptr (.typedef "nghttp2_rcbuf" (.structTy "nghttp2_rcbuf")))))
    (hfl2 : fieldLayout? prog.tags (.anonStruct [("name", (.ptr (.typedef "nghttp2_rcbuf" (.structTy "nghttp2_rcbuf")))), ("value", (.ptr (.typedef "nghttp2_rcbuf" (.structTy "nghttp2_rcbuf")))), ("token", (.typedef "int32_t" (.typedef "__int32_t" (.int .i32)))), ("flags", (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))]) "name" = some (0, (.ptr (.typedef "nghttp2_rcbuf" (.structTy "nghttp2_rcbuf"))))) :
    PCMBodyValid prog cfg ext n "nghttp2_hd_entry_free" Nghttp2.Lib.Hd.hdTU_fn_nghttp2_hd_entry_free (nghttp2_hd_entry_free_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, q, v1, v0, gc0, gc1⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `nghttp2_hd_inflate_change_table_size`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `hd_context_shrink_table_size`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def nghttp2_hd_inflate_change_table_size_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Nghttp2.Lib.Hd.hdTU_fn_nghttp2_hd_inflate_change_table_size.params.map (·.ty)
  retTy := Nghttp2.Lib.Hd.hdTU_fn_nghttp2_hd_inflate_change_table_size.retTy
  ghost := BlockId × Nat × BitVec 64 × BitVec 64 × BitVec 32 × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .u64 g.2.2.1] ∧ g.2.1 + 228 < ptrDiffLimit⌝ ∗
    PointsToRW tags g.1 (g.2.1 + 48) (.typedef "size_t" (.int .u64)) (.int .u64 g.2.2.2.1) ∗
    PointsToAny tags g.1 (g.2.1 + 200) (.typedef "size_t" (.int .u64)) ∗
    PointsToAny tags g.1 (g.2.1 + 208) (.typedef "size_t" (.int .u64)) ∗
    PointsToRW tags g.1 (g.2.1 + 228) (.typedef "nghttp2_hd_inflate_state" (.int .u32)) (.int .u32 g.2.2.2.2.1) ∗
    P0 g.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑(g.2.1 + 0) : Int)), Val.null]
  post := fun _ _ rv => ⌜PCMRetCanon Nghttp2.Lib.Hd.hdTU_fn_nghttp2_hd_inflate_change_table_size.retTy rv⌝

theorem nghttp2_hd_inflate_change_table_size_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "nghttp2_hd_inflate_change_table_size" ++ prog.globalEnv).lookup "hd_context_shrink_table_size" = none)
    (hce0 : enumConst? prog.tags "hd_context_shrink_table_size" = none)
    (hcp0 : prog.fnProtos "hd_context_shrink_table_size" = some ((PCMFnSpec.handed [(.ptr (.typedef "nghttp2_hd_context" (.anonStruct [("hd_table", (.typedef "nghttp2_hd_ringbuf" (.anonStruct [("buffer", (.ptr (.ptr (.typedef "nghttp2_hd_entry" (.structTy "nghttp2_hd_entry"))))), ("mask", (.typedef "size_t" (.int .u64))), ("first", (.typedef "size_t" (.int .u64))), ("len", (.typedef "size_t" (.int .u64)))]))), ("mem", (.ptr (.typedef "nghttp2_mem" (.anonStruct [("mem_user_data", (.ptr .void)), ("malloc", (.typedef "nghttp2_malloc" (.fnPtr (.ptr .void) [(.typedef "size_t" (.int .u64)), (.ptr .void)] false))), ("free", (.typedef "nghttp2_free" (.fnPtr .void [(.ptr .void), (.ptr .void)] false))), ("calloc", (.typedef "nghttp2_calloc" (.fnPtr (.ptr .void) [(.typedef "size_t" (.int .u64)), (.typedef "size_t" (.int .u64)), (.ptr .void)] false))), ("realloc", (.typedef "nghttp2_realloc" (.fnPtr (.ptr .void) [(.ptr .void), (.typedef "size_t" (.int .u64)), (.ptr .void)] false)))])))), ("hd_table_bufsize", (.typedef "size_t" (.int .u64))), ("hd_table_bufsize_max", (.typedef "size_t" (.int .u64))), ("next_seq", (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))), ("bad", (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))]))), (.ptr (.typedef "nghttp2_hd_map" (.anonStruct [("table", (.array (.ptr (.typedef "nghttp2_hd_entry" (.structTy "nghttp2_hd_entry"))) (some 128)))])))] false .void P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "nghttp2_hd_context" (.anonStruct [("hd_table", (.typedef "nghttp2_hd_ringbuf" (.anonStruct [("buffer", (.ptr (.ptr (.typedef "nghttp2_hd_entry" (.structTy "nghttp2_hd_entry"))))), ("mask", (.typedef "size_t" (.int .u64))), ("first", (.typedef "size_t" (.int .u64))), ("len", (.typedef "size_t" (.int .u64)))]))), ("mem", (.ptr (.typedef "nghttp2_mem" (.anonStruct [("mem_user_data", (.ptr .void)), ("malloc", (.typedef "nghttp2_malloc" (.fnPtr (.ptr .void) [(.typedef "size_t" (.int .u64)), (.ptr .void)] false))), ("free", (.typedef "nghttp2_free" (.fnPtr .void [(.ptr .void), (.ptr .void)] false))), ("calloc", (.typedef "nghttp2_calloc" (.fnPtr (.ptr .void) [(.typedef "size_t" (.int .u64)), (.typedef "size_t" (.int .u64)), (.ptr .void)] false))), ("realloc", (.typedef "nghttp2_realloc" (.fnPtr (.ptr .void) [(.ptr .void), (.typedef "size_t" (.int .u64)), (.ptr .void)] false)))])))), ("hd_table_bufsize", (.typedef "size_t" (.int .u64))), ("hd_table_bufsize_max", (.typedef "size_t" (.int .u64))), ("next_seq", (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))), ("bad", (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))]))), (.ptr (.typedef "nghttp2_hd_map" (.anonStruct [("table", (.array (.ptr (.typedef "nghttp2_hd_entry" (.structTy "nghttp2_hd_entry"))) (some 128)))])))] false .void P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "nghttp2_hd_context" (.anonStruct [("hd_table", (.typedef "nghttp2_hd_ringbuf" (.anonStruct [("buffer", (.ptr (.ptr (.typedef "nghttp2_hd_entry" (.structTy "nghttp2_hd_entry"))))), ("mask", (.typedef "size_t" (.int .u64))), ("first", (.typedef "size_t" (.int .u64))), ("len", (.typedef "size_t" (.int .u64)))]))), ("mem", (.ptr (.typedef "nghttp2_mem" (.anonStruct [("mem_user_data", (.ptr .void)), ("malloc", (.typedef "nghttp2_malloc" (.fnPtr (.ptr .void) [(.typedef "size_t" (.int .u64)), (.ptr .void)] false))), ("free", (.typedef "nghttp2_free" (.fnPtr .void [(.ptr .void), (.ptr .void)] false))), ("calloc", (.typedef "nghttp2_calloc" (.fnPtr (.ptr .void) [(.typedef "size_t" (.int .u64)), (.typedef "size_t" (.int .u64)), (.ptr .void)] false))), ("realloc", (.typedef "nghttp2_realloc" (.fnPtr (.ptr .void) [(.ptr .void), (.typedef "size_t" (.int .u64)), (.ptr .void)] false)))])))), ("hd_table_bufsize", (.typedef "size_t" (.int .u64))), ("hd_table_bufsize_max", (.typedef "size_t" (.int .u64))), ("next_seq", (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))), ("bad", (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))]))), (.ptr (.typedef "nghttp2_hd_map" (.anonStruct [("table", (.array (.ptr (.typedef "nghttp2_hd_entry" (.structTy "nghttp2_hd_entry"))) (some 128)))])))] false .void P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "hd_context_shrink_table_size" (PCMFnSpec.handed [(.ptr (.typedef "nghttp2_hd_context" (.anonStruct [("hd_table", (.typedef "nghttp2_hd_ringbuf" (.anonStruct [("buffer", (.ptr (.ptr (.typedef "nghttp2_hd_entry" (.structTy "nghttp2_hd_entry"))))), ("mask", (.typedef "size_t" (.int .u64))), ("first", (.typedef "size_t" (.int .u64))), ("len", (.typedef "size_t" (.int .u64)))]))), ("mem", (.ptr (.typedef "nghttp2_mem" (.anonStruct [("mem_user_data", (.ptr .void)), ("malloc", (.typedef "nghttp2_malloc" (.fnPtr (.ptr .void) [(.typedef "size_t" (.int .u64)), (.ptr .void)] false))), ("free", (.typedef "nghttp2_free" (.fnPtr .void [(.ptr .void), (.ptr .void)] false))), ("calloc", (.typedef "nghttp2_calloc" (.fnPtr (.ptr .void) [(.typedef "size_t" (.int .u64)), (.typedef "size_t" (.int .u64)), (.ptr .void)] false))), ("realloc", (.typedef "nghttp2_realloc" (.fnPtr (.ptr .void) [(.ptr .void), (.typedef "size_t" (.int .u64)), (.ptr .void)] false)))])))), ("hd_table_bufsize", (.typedef "size_t" (.int .u64))), ("hd_table_bufsize_max", (.typedef "size_t" (.int .u64))), ("next_seq", (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))), ("bad", (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))]))), (.ptr (.typedef "nghttp2_hd_map" (.anonStruct [("table", (.array (.ptr (.typedef "nghttp2_hd_entry" (.structTy "nghttp2_hd_entry"))) (some 128)))])))] false .void P0))
    (hfl0 : fieldLayout? prog.tags (.structTy "nghttp2_hd_inflater") "state" = some (228, (.typedef "nghttp2_hd_inflate_state" (.int .u32))))
    (hfl1 : fieldLayout? prog.tags (.structTy "nghttp2_hd_inflater") "settings_hd_table_bufsize_max" = some (200, (.typedef "size_t" (.int .u64))))
    (hfl2 : fieldLayout? prog.tags (.structTy "nghttp2_hd_inflater") "ctx" = some (0, (.typedef "nghttp2_hd_context" (.anonStruct [("hd_table", (.typedef "nghttp2_hd_ringbuf" (.anonStruct [("buffer", (.ptr (.ptr (.typedef "nghttp2_hd_entry" (.structTy "nghttp2_hd_entry"))))), ("mask", (.typedef "size_t" (.int .u64))), ("first", (.typedef "size_t" (.int .u64))), ("len", (.typedef "size_t" (.int .u64)))]))), ("mem", (.ptr (.typedef "nghttp2_mem" (.anonStruct [("mem_user_data", (.ptr .void)), ("malloc", (.typedef "nghttp2_malloc" (.fnPtr (.ptr .void) [(.typedef "size_t" (.int .u64)), (.ptr .void)] false))), ("free", (.typedef "nghttp2_free" (.fnPtr .void [(.ptr .void), (.ptr .void)] false))), ("calloc", (.typedef "nghttp2_calloc" (.fnPtr (.ptr .void) [(.typedef "size_t" (.int .u64)), (.typedef "size_t" (.int .u64)), (.ptr .void)] false))), ("realloc", (.typedef "nghttp2_realloc" (.fnPtr (.ptr .void) [(.ptr .void), (.typedef "size_t" (.int .u64)), (.ptr .void)] false)))])))), ("hd_table_bufsize", (.typedef "size_t" (.int .u64))), ("hd_table_bufsize_max", (.typedef "size_t" (.int .u64))), ("next_seq", (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))), ("bad", (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))]))))
    (hfl3 : fieldLayout? prog.tags (.anonStruct [("hd_table", (.typedef "nghttp2_hd_ringbuf" (.anonStruct [("buffer", (.ptr (.ptr (.typedef "nghttp2_hd_entry" (.structTy "nghttp2_hd_entry"))))), ("mask", (.typedef "size_t" (.int .u64))), ("first", (.typedef "size_t" (.int .u64))), ("len", (.typedef "size_t" (.int .u64)))]))), ("mem", (.ptr (.typedef "nghttp2_mem" (.anonStruct [("mem_user_data", (.ptr .void)), ("malloc", (.typedef "nghttp2_malloc" (.fnPtr (.ptr .void) [(.typedef "size_t" (.int .u64)), (.ptr .void)] false))), ("free", (.typedef "nghttp2_free" (.fnPtr .void [(.ptr .void), (.ptr .void)] false))), ("calloc", (.typedef "nghttp2_calloc" (.fnPtr (.ptr .void) [(.typedef "size_t" (.int .u64)), (.typedef "size_t" (.int .u64)), (.ptr .void)] false))), ("realloc", (.typedef "nghttp2_realloc" (.fnPtr (.ptr .void) [(.ptr .void), (.typedef "size_t" (.int .u64)), (.ptr .void)] false)))])))), ("hd_table_bufsize", (.typedef "size_t" (.int .u64))), ("hd_table_bufsize_max", (.typedef "size_t" (.int .u64))), ("next_seq", (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))), ("bad", (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))]) "hd_table_bufsize_max" = some (48, (.typedef "size_t" (.int .u64))))
    (hfl4 : fieldLayout? prog.tags (.structTy "nghttp2_hd_inflater") "min_hd_table_bufsize_max" = some (208, (.typedef "size_t" (.int .u64))))
    (hen0 : enumConst? prog.tags "NGHTTP2_HD_STATE_EXPECT_TABLE_SIZE" = some 0)
    (hgl0 : (prog.fnStatics "nghttp2_hd_inflate_change_table_size" ++ prog.globalEnv).lookup "NGHTTP2_HD_STATE_EXPECT_TABLE_SIZE" = none)
    (hen1 : enumConst? prog.tags "NGHTTP2_ERR_INVALID_STATE" = some (-519))
    (hgl1 : (prog.fnStatics "nghttp2_hd_inflate_change_table_size" ++ prog.globalEnv).lookup "NGHTTP2_ERR_INVALID_STATE" = none) :
    PCMBodyValid prog cfg ext n "nghttp2_hd_inflate_change_table_size" Nghttp2.Lib.Hd.hdTU_fn_nghttp2_hd_inflate_change_table_size (nghttp2_hd_inflate_change_table_size_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, _x1, v2, v0, gc0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `nghttp2_hd_inflate_end_headers`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `hd_inflate_keep_free`, `nghttp2_rcbuf_decref`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def nghttp2_hd_inflate_end_headers_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) {G1 : Type} (P1 : G1 → List Val → PProp) : PCMFnSpec where
  paramTys := Nghttp2.Lib.Hd.hdTU_fn_nghttp2_hd_inflate_end_headers.params.map (·.ty)
  retTy := Nghttp2.Lib.Hd.hdTU_fn_nghttp2_hd_inflate_end_headers.retTy
  ghost := BlockId × Nat × Val × Val × G0 × G1 × G1
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 228 < ptrDiffLimit⌝ ∗
    PointsToRW tags g.1 (g.2.1 + 152) (.ptr (.typedef "nghttp2_rcbuf" (.structTy "nghttp2_rcbuf"))) g.2.2.1 ∗
    PointsToRW tags g.1 (g.2.1 + 160) (.ptr (.typedef "nghttp2_rcbuf" (.structTy "nghttp2_rcbuf"))) g.2.2.2.1 ∗
    PointsToAny tags g.1 (g.2.1 + 228) (.typedef "nghttp2_hd_inflate_state" (.int .u32)) ∗
    P0 g.2.2.2.2.1 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int))] ∗
    P1 g.2.2.2.2.2.1 [g.2.2.2.1] ∗
    P1 g.2.2.2.2.2.2 [g.2.2.1]
  post := fun g _ rv =>
    ⌜PCMRetCanon Nghttp2.Lib.Hd.hdTU_fn_nghttp2_hd_inflate_end_headers.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 152) (.ptr (.typedef "nghttp2_rcbuf" (.structTy "nghttp2_rcbuf"))) ∗
    PointsToAny tags g.1 (g.2.1 + 160) (.ptr (.typedef "nghttp2_rcbuf" (.structTy "nghttp2_rcbuf"))) ∗
    PointsToAny tags g.1 (g.2.1 + 228) (.typedef "nghttp2_hd_inflate_state" (.int .u32))

theorem nghttp2_hd_inflate_end_headers_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp} {G1 : Type} {P1 : G1 → List Val → PProp}
    (hcl0 : (prog.fnStatics "nghttp2_hd_inflate_end_headers" ++ prog.globalEnv).lookup "hd_inflate_keep_free" = none)
    (hce0 : enumConst? prog.tags "hd_inflate_keep_free" = none)
    (hcp0 : prog.fnProtos "hd_inflate_keep_free" = some ((PCMFnSpec.handed [(.ptr (.typedef "nghttp2_hd_inflater" (.structTy "nghttp2_hd_inflater")))] false .void P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "nghttp2_hd_inflater" (.structTy "nghttp2_hd_inflater")))] false .void P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "nghttp2_hd_inflater" (.structTy "nghttp2_hd_inflater")))] false .void P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "hd_inflate_keep_free" (PCMFnSpec.handed [(.ptr (.typedef "nghttp2_hd_inflater" (.structTy "nghttp2_hd_inflater")))] false .void P0))
    (hcl1 : (prog.fnStatics "nghttp2_hd_inflate_end_headers" ++ prog.globalEnv).lookup "nghttp2_rcbuf_decref" = none)
    (hce1 : enumConst? prog.tags "nghttp2_rcbuf_decref" = none)
    (hcp1 : prog.fnProtos "nghttp2_rcbuf_decref" = some ((PCMFnSpec.handed [(.ptr (.typedef "nghttp2_rcbuf" (.structTy "nghttp2_rcbuf")))] false .void P1).retTy, (PCMFnSpec.handed [(.ptr (.typedef "nghttp2_rcbuf" (.structTy "nghttp2_rcbuf")))] false .void P1).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "nghttp2_rcbuf" (.structTy "nghttp2_rcbuf")))] false .void P1).variadic))
    (hcv1 : ∀ i, PCMFnValid prog cfg ext i "nghttp2_rcbuf_decref" (PCMFnSpec.handed [(.ptr (.typedef "nghttp2_rcbuf" (.structTy "nghttp2_rcbuf")))] false .void P1))
    (hfl0 : fieldLayout? prog.tags (.structTy "nghttp2_hd_inflater") "valuercbuf" = some (160, (.ptr (.typedef "nghttp2_rcbuf" (.structTy "nghttp2_rcbuf")))))
    (hfl1 : fieldLayout? prog.tags (.structTy "nghttp2_hd_inflater") "namercbuf" = some (152, (.ptr (.typedef "nghttp2_rcbuf" (.structTy "nghttp2_rcbuf")))))
    (hfl2 : fieldLayout? prog.tags (.structTy "nghttp2_hd_inflater") "state" = some (228, (.typedef "nghttp2_hd_inflate_state" (.int .u32))))
    (hen0 : enumConst? prog.tags "NGHTTP2_HD_STATE_INFLATE_START" = some 1)
    (hgl0 : (prog.fnStatics "nghttp2_hd_inflate_end_headers" ++ prog.globalEnv).lookup "NGHTTP2_HD_STATE_INFLATE_START" = none) :
    PCMBodyValid prog cfg ext n "nghttp2_hd_inflate_end_headers" Nghttp2.Lib.Hd.hdTU_fn_nghttp2_hd_inflate_end_headers (nghttp2_hd_inflate_end_headers_inferred_spec prog.tags P0 P1) := by
  have _hcv0 := hcv0 n
  have _hcv1 := hcv1 n
  pcm_enter
  rcases _g with ⟨b0, o0, v1, v0, gc0, gc1, gc2⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `nghttp2_hd_inflate_free`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `hd_inflate_keep_free`, `nghttp2_rcbuf_decref`, `hd_context_free`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def nghttp2_hd_inflate_free_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) {G1 : Type} (P1 : G1 → List Val → PProp) {G2 : Type} (P2 : G2 → List Val → PProp) : PCMFnSpec where
  paramTys := Nghttp2.Lib.Hd.hdTU_fn_nghttp2_hd_inflate_free.params.map (·.ty)
  retTy := Nghttp2.Lib.Hd.hdTU_fn_nghttp2_hd_inflate_free.retTy
  ghost := BlockId × Nat × Frac × Val × Val × G0 × G1 × G1 × G2
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 160 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 152) g.2.2.1 (.ptr (.typedef "nghttp2_rcbuf" (.structTy "nghttp2_rcbuf"))) g.2.2.2.1 ∗
    PointsTo tags g.1 (g.2.1 + 160) g.2.2.1 (.ptr (.typedef "nghttp2_rcbuf" (.structTy "nghttp2_rcbuf"))) g.2.2.2.2.1 ∗
    P0 g.2.2.2.2.2.1 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int))] ∗
    P1 g.2.2.2.2.2.2.1 [g.2.2.2.2.1] ∗
    P1 g.2.2.2.2.2.2.2.1 [g.2.2.2.1] ∗
    P2 g.2.2.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑(g.2.1 + 0) : Int))]
  post := fun g _ rv =>
    ⌜PCMRetCanon Nghttp2.Lib.Hd.hdTU_fn_nghttp2_hd_inflate_free.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 152) g.2.2.1 (.ptr (.typedef "nghttp2_rcbuf" (.structTy "nghttp2_rcbuf"))) g.2.2.2.1 ∗
    PointsTo tags g.1 (g.2.1 + 160) g.2.2.1 (.ptr (.typedef "nghttp2_rcbuf" (.structTy "nghttp2_rcbuf"))) g.2.2.2.2.1

theorem nghttp2_hd_inflate_free_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp} {G1 : Type} {P1 : G1 → List Val → PProp} {G2 : Type} {P2 : G2 → List Val → PProp}
    (hcl0 : (prog.fnStatics "nghttp2_hd_inflate_free" ++ prog.globalEnv).lookup "hd_inflate_keep_free" = none)
    (hce0 : enumConst? prog.tags "hd_inflate_keep_free" = none)
    (hcp0 : prog.fnProtos "hd_inflate_keep_free" = some ((PCMFnSpec.handed [(.ptr (.typedef "nghttp2_hd_inflater" (.structTy "nghttp2_hd_inflater")))] false .void P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "nghttp2_hd_inflater" (.structTy "nghttp2_hd_inflater")))] false .void P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "nghttp2_hd_inflater" (.structTy "nghttp2_hd_inflater")))] false .void P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "hd_inflate_keep_free" (PCMFnSpec.handed [(.ptr (.typedef "nghttp2_hd_inflater" (.structTy "nghttp2_hd_inflater")))] false .void P0))
    (hcl1 : (prog.fnStatics "nghttp2_hd_inflate_free" ++ prog.globalEnv).lookup "nghttp2_rcbuf_decref" = none)
    (hce1 : enumConst? prog.tags "nghttp2_rcbuf_decref" = none)
    (hcp1 : prog.fnProtos "nghttp2_rcbuf_decref" = some ((PCMFnSpec.handed [(.ptr (.typedef "nghttp2_rcbuf" (.structTy "nghttp2_rcbuf")))] false .void P1).retTy, (PCMFnSpec.handed [(.ptr (.typedef "nghttp2_rcbuf" (.structTy "nghttp2_rcbuf")))] false .void P1).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "nghttp2_rcbuf" (.structTy "nghttp2_rcbuf")))] false .void P1).variadic))
    (hcv1 : ∀ i, PCMFnValid prog cfg ext i "nghttp2_rcbuf_decref" (PCMFnSpec.handed [(.ptr (.typedef "nghttp2_rcbuf" (.structTy "nghttp2_rcbuf")))] false .void P1))
    (hcl2 : (prog.fnStatics "nghttp2_hd_inflate_free" ++ prog.globalEnv).lookup "hd_context_free" = none)
    (hce2 : enumConst? prog.tags "hd_context_free" = none)
    (hcp2 : prog.fnProtos "hd_context_free" = some ((PCMFnSpec.handed [(.ptr (.typedef "nghttp2_hd_context" (.anonStruct [("hd_table", (.typedef "nghttp2_hd_ringbuf" (.anonStruct [("buffer", (.ptr (.ptr (.typedef "nghttp2_hd_entry" (.structTy "nghttp2_hd_entry"))))), ("mask", (.typedef "size_t" (.int .u64))), ("first", (.typedef "size_t" (.int .u64))), ("len", (.typedef "size_t" (.int .u64)))]))), ("mem", (.ptr (.typedef "nghttp2_mem" (.anonStruct [("mem_user_data", (.ptr .void)), ("malloc", (.typedef "nghttp2_malloc" (.fnPtr (.ptr .void) [(.typedef "size_t" (.int .u64)), (.ptr .void)] false))), ("free", (.typedef "nghttp2_free" (.fnPtr .void [(.ptr .void), (.ptr .void)] false))), ("calloc", (.typedef "nghttp2_calloc" (.fnPtr (.ptr .void) [(.typedef "size_t" (.int .u64)), (.typedef "size_t" (.int .u64)), (.ptr .void)] false))), ("realloc", (.typedef "nghttp2_realloc" (.fnPtr (.ptr .void) [(.ptr .void), (.typedef "size_t" (.int .u64)), (.ptr .void)] false)))])))), ("hd_table_bufsize", (.typedef "size_t" (.int .u64))), ("hd_table_bufsize_max", (.typedef "size_t" (.int .u64))), ("next_seq", (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))), ("bad", (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))])))] false .void P2).retTy, (PCMFnSpec.handed [(.ptr (.typedef "nghttp2_hd_context" (.anonStruct [("hd_table", (.typedef "nghttp2_hd_ringbuf" (.anonStruct [("buffer", (.ptr (.ptr (.typedef "nghttp2_hd_entry" (.structTy "nghttp2_hd_entry"))))), ("mask", (.typedef "size_t" (.int .u64))), ("first", (.typedef "size_t" (.int .u64))), ("len", (.typedef "size_t" (.int .u64)))]))), ("mem", (.ptr (.typedef "nghttp2_mem" (.anonStruct [("mem_user_data", (.ptr .void)), ("malloc", (.typedef "nghttp2_malloc" (.fnPtr (.ptr .void) [(.typedef "size_t" (.int .u64)), (.ptr .void)] false))), ("free", (.typedef "nghttp2_free" (.fnPtr .void [(.ptr .void), (.ptr .void)] false))), ("calloc", (.typedef "nghttp2_calloc" (.fnPtr (.ptr .void) [(.typedef "size_t" (.int .u64)), (.typedef "size_t" (.int .u64)), (.ptr .void)] false))), ("realloc", (.typedef "nghttp2_realloc" (.fnPtr (.ptr .void) [(.ptr .void), (.typedef "size_t" (.int .u64)), (.ptr .void)] false)))])))), ("hd_table_bufsize", (.typedef "size_t" (.int .u64))), ("hd_table_bufsize_max", (.typedef "size_t" (.int .u64))), ("next_seq", (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))), ("bad", (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))])))] false .void P2).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "nghttp2_hd_context" (.anonStruct [("hd_table", (.typedef "nghttp2_hd_ringbuf" (.anonStruct [("buffer", (.ptr (.ptr (.typedef "nghttp2_hd_entry" (.structTy "nghttp2_hd_entry"))))), ("mask", (.typedef "size_t" (.int .u64))), ("first", (.typedef "size_t" (.int .u64))), ("len", (.typedef "size_t" (.int .u64)))]))), ("mem", (.ptr (.typedef "nghttp2_mem" (.anonStruct [("mem_user_data", (.ptr .void)), ("malloc", (.typedef "nghttp2_malloc" (.fnPtr (.ptr .void) [(.typedef "size_t" (.int .u64)), (.ptr .void)] false))), ("free", (.typedef "nghttp2_free" (.fnPtr .void [(.ptr .void), (.ptr .void)] false))), ("calloc", (.typedef "nghttp2_calloc" (.fnPtr (.ptr .void) [(.typedef "size_t" (.int .u64)), (.typedef "size_t" (.int .u64)), (.ptr .void)] false))), ("realloc", (.typedef "nghttp2_realloc" (.fnPtr (.ptr .void) [(.ptr .void), (.typedef "size_t" (.int .u64)), (.ptr .void)] false)))])))), ("hd_table_bufsize", (.typedef "size_t" (.int .u64))), ("hd_table_bufsize_max", (.typedef "size_t" (.int .u64))), ("next_seq", (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))), ("bad", (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))])))] false .void P2).variadic))
    (hcv2 : ∀ i, PCMFnValid prog cfg ext i "hd_context_free" (PCMFnSpec.handed [(.ptr (.typedef "nghttp2_hd_context" (.anonStruct [("hd_table", (.typedef "nghttp2_hd_ringbuf" (.anonStruct [("buffer", (.ptr (.ptr (.typedef "nghttp2_hd_entry" (.structTy "nghttp2_hd_entry"))))), ("mask", (.typedef "size_t" (.int .u64))), ("first", (.typedef "size_t" (.int .u64))), ("len", (.typedef "size_t" (.int .u64)))]))), ("mem", (.ptr (.typedef "nghttp2_mem" (.anonStruct [("mem_user_data", (.ptr .void)), ("malloc", (.typedef "nghttp2_malloc" (.fnPtr (.ptr .void) [(.typedef "size_t" (.int .u64)), (.ptr .void)] false))), ("free", (.typedef "nghttp2_free" (.fnPtr .void [(.ptr .void), (.ptr .void)] false))), ("calloc", (.typedef "nghttp2_calloc" (.fnPtr (.ptr .void) [(.typedef "size_t" (.int .u64)), (.typedef "size_t" (.int .u64)), (.ptr .void)] false))), ("realloc", (.typedef "nghttp2_realloc" (.fnPtr (.ptr .void) [(.ptr .void), (.typedef "size_t" (.int .u64)), (.ptr .void)] false)))])))), ("hd_table_bufsize", (.typedef "size_t" (.int .u64))), ("hd_table_bufsize_max", (.typedef "size_t" (.int .u64))), ("next_seq", (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))), ("bad", (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))])))] false .void P2))
    (hfl0 : fieldLayout? prog.tags (.structTy "nghttp2_hd_inflater") "valuercbuf" = some (160, (.ptr (.typedef "nghttp2_rcbuf" (.structTy "nghttp2_rcbuf")))))
    (hfl1 : fieldLayout? prog.tags (.structTy "nghttp2_hd_inflater") "namercbuf" = some (152, (.ptr (.typedef "nghttp2_rcbuf" (.structTy "nghttp2_rcbuf")))))
    (hfl2 : fieldLayout? prog.tags (.structTy "nghttp2_hd_inflater") "ctx" = some (0, (.typedef "nghttp2_hd_context" (.anonStruct [("hd_table", (.typedef "nghttp2_hd_ringbuf" (.anonStruct [("buffer", (.ptr (.ptr (.typedef "nghttp2_hd_entry" (.structTy "nghttp2_hd_entry"))))), ("mask", (.typedef "size_t" (.int .u64))), ("first", (.typedef "size_t" (.int .u64))), ("len", (.typedef "size_t" (.int .u64)))]))), ("mem", (.ptr (.typedef "nghttp2_mem" (.anonStruct [("mem_user_data", (.ptr .void)), ("malloc", (.typedef "nghttp2_malloc" (.fnPtr (.ptr .void) [(.typedef "size_t" (.int .u64)), (.ptr .void)] false))), ("free", (.typedef "nghttp2_free" (.fnPtr .void [(.ptr .void), (.ptr .void)] false))), ("calloc", (.typedef "nghttp2_calloc" (.fnPtr (.ptr .void) [(.typedef "size_t" (.int .u64)), (.typedef "size_t" (.int .u64)), (.ptr .void)] false))), ("realloc", (.typedef "nghttp2_realloc" (.fnPtr (.ptr .void) [(.ptr .void), (.typedef "size_t" (.int .u64)), (.ptr .void)] false)))])))), ("hd_table_bufsize", (.typedef "size_t" (.int .u64))), ("hd_table_bufsize_max", (.typedef "size_t" (.int .u64))), ("next_seq", (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))), ("bad", (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))])))) :
    PCMBodyValid prog cfg ext n "nghttp2_hd_inflate_free" Nghttp2.Lib.Hd.hdTU_fn_nghttp2_hd_inflate_free (nghttp2_hd_inflate_free_inferred_spec prog.tags P0 P1 P2) := by
  have _hcv0 := hcv0 n
  have _hcv1 := hcv1 n
  have _hcv2 := hcv2 n
  pcm_enter
  rcases _g with ⟨b0, o0, q, v1, v0, gc0, gc1, gc2, gc3⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `nghttp2_hd_inflate_get_num_table_entries`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `get_max_index`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def nghttp2_hd_inflate_get_num_table_entries_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Nghttp2.Lib.Hd.hdTU_fn_nghttp2_hd_inflate_get_num_table_entries.params.map (·.ty)
  retTy := Nghttp2.Lib.Hd.hdTU_fn_nghttp2_hd_inflate_get_num_table_entries.retTy
  ghost := BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2 [Val.ptr g.1 (Int64.ofInt (↑(g.2.1 + 0) : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Nghttp2.Lib.Hd.hdTU_fn_nghttp2_hd_inflate_get_num_table_entries.retTy rv⌝

theorem nghttp2_hd_inflate_get_num_table_entries_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "nghttp2_hd_inflate_get_num_table_entries" ++ prog.globalEnv).lookup "get_max_index" = none)
    (hce0 : enumConst? prog.tags "get_max_index" = none)
    (hcp0 : prog.fnProtos "get_max_index" = some ((PCMFnSpec.handed [(.ptr (.typedef "nghttp2_hd_context" (.anonStruct [("hd_table", (.typedef "nghttp2_hd_ringbuf" (.anonStruct [("buffer", (.ptr (.ptr (.typedef "nghttp2_hd_entry" (.structTy "nghttp2_hd_entry"))))), ("mask", (.typedef "size_t" (.int .u64))), ("first", (.typedef "size_t" (.int .u64))), ("len", (.typedef "size_t" (.int .u64)))]))), ("mem", (.ptr (.typedef "nghttp2_mem" (.anonStruct [("mem_user_data", (.ptr .void)), ("malloc", (.typedef "nghttp2_malloc" (.fnPtr (.ptr .void) [(.typedef "size_t" (.int .u64)), (.ptr .void)] false))), ("free", (.typedef "nghttp2_free" (.fnPtr .void [(.ptr .void), (.ptr .void)] false))), ("calloc", (.typedef "nghttp2_calloc" (.fnPtr (.ptr .void) [(.typedef "size_t" (.int .u64)), (.typedef "size_t" (.int .u64)), (.ptr .void)] false))), ("realloc", (.typedef "nghttp2_realloc" (.fnPtr (.ptr .void) [(.ptr .void), (.typedef "size_t" (.int .u64)), (.ptr .void)] false)))])))), ("hd_table_bufsize", (.typedef "size_t" (.int .u64))), ("hd_table_bufsize_max", (.typedef "size_t" (.int .u64))), ("next_seq", (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))), ("bad", (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))])))] false (.typedef "size_t" (.int .u64)) P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "nghttp2_hd_context" (.anonStruct [("hd_table", (.typedef "nghttp2_hd_ringbuf" (.anonStruct [("buffer", (.ptr (.ptr (.typedef "nghttp2_hd_entry" (.structTy "nghttp2_hd_entry"))))), ("mask", (.typedef "size_t" (.int .u64))), ("first", (.typedef "size_t" (.int .u64))), ("len", (.typedef "size_t" (.int .u64)))]))), ("mem", (.ptr (.typedef "nghttp2_mem" (.anonStruct [("mem_user_data", (.ptr .void)), ("malloc", (.typedef "nghttp2_malloc" (.fnPtr (.ptr .void) [(.typedef "size_t" (.int .u64)), (.ptr .void)] false))), ("free", (.typedef "nghttp2_free" (.fnPtr .void [(.ptr .void), (.ptr .void)] false))), ("calloc", (.typedef "nghttp2_calloc" (.fnPtr (.ptr .void) [(.typedef "size_t" (.int .u64)), (.typedef "size_t" (.int .u64)), (.ptr .void)] false))), ("realloc", (.typedef "nghttp2_realloc" (.fnPtr (.ptr .void) [(.ptr .void), (.typedef "size_t" (.int .u64)), (.ptr .void)] false)))])))), ("hd_table_bufsize", (.typedef "size_t" (.int .u64))), ("hd_table_bufsize_max", (.typedef "size_t" (.int .u64))), ("next_seq", (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))), ("bad", (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))])))] false (.typedef "size_t" (.int .u64)) P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "nghttp2_hd_context" (.anonStruct [("hd_table", (.typedef "nghttp2_hd_ringbuf" (.anonStruct [("buffer", (.ptr (.ptr (.typedef "nghttp2_hd_entry" (.structTy "nghttp2_hd_entry"))))), ("mask", (.typedef "size_t" (.int .u64))), ("first", (.typedef "size_t" (.int .u64))), ("len", (.typedef "size_t" (.int .u64)))]))), ("mem", (.ptr (.typedef "nghttp2_mem" (.anonStruct [("mem_user_data", (.ptr .void)), ("malloc", (.typedef "nghttp2_malloc" (.fnPtr (.ptr .void) [(.typedef "size_t" (.int .u64)), (.ptr .void)] false))), ("free", (.typedef "nghttp2_free" (.fnPtr .void [(.ptr .void), (.ptr .void)] false))), ("calloc", (.typedef "nghttp2_calloc" (.fnPtr (.ptr .void) [(.typedef "size_t" (.int .u64)), (.typedef "size_t" (.int .u64)), (.ptr .void)] false))), ("realloc", (.typedef "nghttp2_realloc" (.fnPtr (.ptr .void) [(.ptr .void), (.typedef "size_t" (.int .u64)), (.ptr .void)] false)))])))), ("hd_table_bufsize", (.typedef "size_t" (.int .u64))), ("hd_table_bufsize_max", (.typedef "size_t" (.int .u64))), ("next_seq", (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))), ("bad", (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))])))] false (.typedef "size_t" (.int .u64)) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "get_max_index" (PCMFnSpec.handed [(.ptr (.typedef "nghttp2_hd_context" (.anonStruct [("hd_table", (.typedef "nghttp2_hd_ringbuf" (.anonStruct [("buffer", (.ptr (.ptr (.typedef "nghttp2_hd_entry" (.structTy "nghttp2_hd_entry"))))), ("mask", (.typedef "size_t" (.int .u64))), ("first", (.typedef "size_t" (.int .u64))), ("len", (.typedef "size_t" (.int .u64)))]))), ("mem", (.ptr (.typedef "nghttp2_mem" (.anonStruct [("mem_user_data", (.ptr .void)), ("malloc", (.typedef "nghttp2_malloc" (.fnPtr (.ptr .void) [(.typedef "size_t" (.int .u64)), (.ptr .void)] false))), ("free", (.typedef "nghttp2_free" (.fnPtr .void [(.ptr .void), (.ptr .void)] false))), ("calloc", (.typedef "nghttp2_calloc" (.fnPtr (.ptr .void) [(.typedef "size_t" (.int .u64)), (.typedef "size_t" (.int .u64)), (.ptr .void)] false))), ("realloc", (.typedef "nghttp2_realloc" (.fnPtr (.ptr .void) [(.ptr .void), (.typedef "size_t" (.int .u64)), (.ptr .void)] false)))])))), ("hd_table_bufsize", (.typedef "size_t" (.int .u64))), ("hd_table_bufsize_max", (.typedef "size_t" (.int .u64))), ("next_seq", (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))), ("bad", (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))])))] false (.typedef "size_t" (.int .u64)) P0))
    (hfl0 : fieldLayout? prog.tags (.structTy "nghttp2_hd_inflater") "ctx" = some (0, (.typedef "nghttp2_hd_context" (.anonStruct [("hd_table", (.typedef "nghttp2_hd_ringbuf" (.anonStruct [("buffer", (.ptr (.ptr (.typedef "nghttp2_hd_entry" (.structTy "nghttp2_hd_entry"))))), ("mask", (.typedef "size_t" (.int .u64))), ("first", (.typedef "size_t" (.int .u64))), ("len", (.typedef "size_t" (.int .u64)))]))), ("mem", (.ptr (.typedef "nghttp2_mem" (.anonStruct [("mem_user_data", (.ptr .void)), ("malloc", (.typedef "nghttp2_malloc" (.fnPtr (.ptr .void) [(.typedef "size_t" (.int .u64)), (.ptr .void)] false))), ("free", (.typedef "nghttp2_free" (.fnPtr .void [(.ptr .void), (.ptr .void)] false))), ("calloc", (.typedef "nghttp2_calloc" (.fnPtr (.ptr .void) [(.typedef "size_t" (.int .u64)), (.typedef "size_t" (.int .u64)), (.ptr .void)] false))), ("realloc", (.typedef "nghttp2_realloc" (.fnPtr (.ptr .void) [(.ptr .void), (.typedef "size_t" (.int .u64)), (.ptr .void)] false)))])))), ("hd_table_bufsize", (.typedef "size_t" (.int .u64))), ("hd_table_bufsize_max", (.typedef "size_t" (.int .u64))), ("next_seq", (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))), ("bad", (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))])))) :
    PCMBodyValid prog cfg ext n "nghttp2_hd_inflate_get_num_table_entries" Nghttp2.Lib.Hd.hdTU_fn_nghttp2_hd_inflate_get_num_table_entries (nghttp2_hd_inflate_get_num_table_entries_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, gc0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `nghttp2_hd_inflate_get_table_entry`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `hd_get_table_entry`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def nghttp2_hd_inflate_get_table_entry_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Nghttp2.Lib.Hd.hdTU_fn_nghttp2_hd_inflate_get_table_entry.params.map (·.ty)
  retTy := Nghttp2.Lib.Hd.hdTU_fn_nghttp2_hd_inflate_get_table_entry.retTy
  ghost := BlockId × Nat × BitVec 64 × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .u64 g.2.2.1] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑(g.2.1 + 0) : Int)), Val.int IntKind.u64 g.2.2.1]
  post := fun _ _ rv => ⌜PCMRetCanon Nghttp2.Lib.Hd.hdTU_fn_nghttp2_hd_inflate_get_table_entry.retTy rv⌝

theorem nghttp2_hd_inflate_get_table_entry_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "nghttp2_hd_inflate_get_table_entry" ++ prog.globalEnv).lookup "hd_get_table_entry" = none)
    (hce0 : enumConst? prog.tags "hd_get_table_entry" = none)
    (hcp0 : prog.fnProtos "hd_get_table_entry" = some ((PCMFnSpec.handed [(.ptr (.typedef "nghttp2_hd_context" (.anonStruct [("hd_table", (.typedef "nghttp2_hd_ringbuf" (.anonStruct [("buffer", (.ptr (.ptr (.typedef "nghttp2_hd_entry" (.structTy "nghttp2_hd_entry"))))), ("mask", (.typedef "size_t" (.int .u64))), ("first", (.typedef "size_t" (.int .u64))), ("len", (.typedef "size_t" (.int .u64)))]))), ("mem", (.ptr (.typedef "nghttp2_mem" (.anonStruct [("mem_user_data", (.ptr .void)), ("malloc", (.typedef "nghttp2_malloc" (.fnPtr (.ptr .void) [(.typedef "size_t" (.int .u64)), (.ptr .void)] false))), ("free", (.typedef "nghttp2_free" (.fnPtr .void [(.ptr .void), (.ptr .void)] false))), ("calloc", (.typedef "nghttp2_calloc" (.fnPtr (.ptr .void) [(.typedef "size_t" (.int .u64)), (.typedef "size_t" (.int .u64)), (.ptr .void)] false))), ("realloc", (.typedef "nghttp2_realloc" (.fnPtr (.ptr .void) [(.ptr .void), (.typedef "size_t" (.int .u64)), (.ptr .void)] false)))])))), ("hd_table_bufsize", (.typedef "size_t" (.int .u64))), ("hd_table_bufsize_max", (.typedef "size_t" (.int .u64))), ("next_seq", (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))), ("bad", (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))]))), (.typedef "size_t" (.int .u64))] false (.ptr (.const_ (.typedef "nghttp2_nv" (.anonStruct [("name", (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), ("value", (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), ("namelen", (.typedef "size_t" (.int .u64))), ("valuelen", (.typedef "size_t" (.int .u64))), ("flags", (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))])))) P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "nghttp2_hd_context" (.anonStruct [("hd_table", (.typedef "nghttp2_hd_ringbuf" (.anonStruct [("buffer", (.ptr (.ptr (.typedef "nghttp2_hd_entry" (.structTy "nghttp2_hd_entry"))))), ("mask", (.typedef "size_t" (.int .u64))), ("first", (.typedef "size_t" (.int .u64))), ("len", (.typedef "size_t" (.int .u64)))]))), ("mem", (.ptr (.typedef "nghttp2_mem" (.anonStruct [("mem_user_data", (.ptr .void)), ("malloc", (.typedef "nghttp2_malloc" (.fnPtr (.ptr .void) [(.typedef "size_t" (.int .u64)), (.ptr .void)] false))), ("free", (.typedef "nghttp2_free" (.fnPtr .void [(.ptr .void), (.ptr .void)] false))), ("calloc", (.typedef "nghttp2_calloc" (.fnPtr (.ptr .void) [(.typedef "size_t" (.int .u64)), (.typedef "size_t" (.int .u64)), (.ptr .void)] false))), ("realloc", (.typedef "nghttp2_realloc" (.fnPtr (.ptr .void) [(.ptr .void), (.typedef "size_t" (.int .u64)), (.ptr .void)] false)))])))), ("hd_table_bufsize", (.typedef "size_t" (.int .u64))), ("hd_table_bufsize_max", (.typedef "size_t" (.int .u64))), ("next_seq", (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))), ("bad", (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))]))), (.typedef "size_t" (.int .u64))] false (.ptr (.const_ (.typedef "nghttp2_nv" (.anonStruct [("name", (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), ("value", (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), ("namelen", (.typedef "size_t" (.int .u64))), ("valuelen", (.typedef "size_t" (.int .u64))), ("flags", (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))])))) P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "nghttp2_hd_context" (.anonStruct [("hd_table", (.typedef "nghttp2_hd_ringbuf" (.anonStruct [("buffer", (.ptr (.ptr (.typedef "nghttp2_hd_entry" (.structTy "nghttp2_hd_entry"))))), ("mask", (.typedef "size_t" (.int .u64))), ("first", (.typedef "size_t" (.int .u64))), ("len", (.typedef "size_t" (.int .u64)))]))), ("mem", (.ptr (.typedef "nghttp2_mem" (.anonStruct [("mem_user_data", (.ptr .void)), ("malloc", (.typedef "nghttp2_malloc" (.fnPtr (.ptr .void) [(.typedef "size_t" (.int .u64)), (.ptr .void)] false))), ("free", (.typedef "nghttp2_free" (.fnPtr .void [(.ptr .void), (.ptr .void)] false))), ("calloc", (.typedef "nghttp2_calloc" (.fnPtr (.ptr .void) [(.typedef "size_t" (.int .u64)), (.typedef "size_t" (.int .u64)), (.ptr .void)] false))), ("realloc", (.typedef "nghttp2_realloc" (.fnPtr (.ptr .void) [(.ptr .void), (.typedef "size_t" (.int .u64)), (.ptr .void)] false)))])))), ("hd_table_bufsize", (.typedef "size_t" (.int .u64))), ("hd_table_bufsize_max", (.typedef "size_t" (.int .u64))), ("next_seq", (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))), ("bad", (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))]))), (.typedef "size_t" (.int .u64))] false (.ptr (.const_ (.typedef "nghttp2_nv" (.anonStruct [("name", (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), ("value", (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), ("namelen", (.typedef "size_t" (.int .u64))), ("valuelen", (.typedef "size_t" (.int .u64))), ("flags", (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))])))) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "hd_get_table_entry" (PCMFnSpec.handed [(.ptr (.typedef "nghttp2_hd_context" (.anonStruct [("hd_table", (.typedef "nghttp2_hd_ringbuf" (.anonStruct [("buffer", (.ptr (.ptr (.typedef "nghttp2_hd_entry" (.structTy "nghttp2_hd_entry"))))), ("mask", (.typedef "size_t" (.int .u64))), ("first", (.typedef "size_t" (.int .u64))), ("len", (.typedef "size_t" (.int .u64)))]))), ("mem", (.ptr (.typedef "nghttp2_mem" (.anonStruct [("mem_user_data", (.ptr .void)), ("malloc", (.typedef "nghttp2_malloc" (.fnPtr (.ptr .void) [(.typedef "size_t" (.int .u64)), (.ptr .void)] false))), ("free", (.typedef "nghttp2_free" (.fnPtr .void [(.ptr .void), (.ptr .void)] false))), ("calloc", (.typedef "nghttp2_calloc" (.fnPtr (.ptr .void) [(.typedef "size_t" (.int .u64)), (.typedef "size_t" (.int .u64)), (.ptr .void)] false))), ("realloc", (.typedef "nghttp2_realloc" (.fnPtr (.ptr .void) [(.ptr .void), (.typedef "size_t" (.int .u64)), (.ptr .void)] false)))])))), ("hd_table_bufsize", (.typedef "size_t" (.int .u64))), ("hd_table_bufsize_max", (.typedef "size_t" (.int .u64))), ("next_seq", (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))), ("bad", (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))]))), (.typedef "size_t" (.int .u64))] false (.ptr (.const_ (.typedef "nghttp2_nv" (.anonStruct [("name", (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), ("value", (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), ("namelen", (.typedef "size_t" (.int .u64))), ("valuelen", (.typedef "size_t" (.int .u64))), ("flags", (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))])))) P0))
    (hfl0 : fieldLayout? prog.tags (.structTy "nghttp2_hd_inflater") "ctx" = some (0, (.typedef "nghttp2_hd_context" (.anonStruct [("hd_table", (.typedef "nghttp2_hd_ringbuf" (.anonStruct [("buffer", (.ptr (.ptr (.typedef "nghttp2_hd_entry" (.structTy "nghttp2_hd_entry"))))), ("mask", (.typedef "size_t" (.int .u64))), ("first", (.typedef "size_t" (.int .u64))), ("len", (.typedef "size_t" (.int .u64)))]))), ("mem", (.ptr (.typedef "nghttp2_mem" (.anonStruct [("mem_user_data", (.ptr .void)), ("malloc", (.typedef "nghttp2_malloc" (.fnPtr (.ptr .void) [(.typedef "size_t" (.int .u64)), (.ptr .void)] false))), ("free", (.typedef "nghttp2_free" (.fnPtr .void [(.ptr .void), (.ptr .void)] false))), ("calloc", (.typedef "nghttp2_calloc" (.fnPtr (.ptr .void) [(.typedef "size_t" (.int .u64)), (.typedef "size_t" (.int .u64)), (.ptr .void)] false))), ("realloc", (.typedef "nghttp2_realloc" (.fnPtr (.ptr .void) [(.ptr .void), (.typedef "size_t" (.int .u64)), (.ptr .void)] false)))])))), ("hd_table_bufsize", (.typedef "size_t" (.int .u64))), ("hd_table_bufsize_max", (.typedef "size_t" (.int .u64))), ("next_seq", (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))), ("bad", (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))])))) :
    PCMBodyValid prog cfg ext n "nghttp2_hd_inflate_get_table_entry" Nghttp2.Lib.Hd.hdTU_fn_nghttp2_hd_inflate_get_table_entry (nghttp2_hd_inflate_get_table_entry_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, _x1, gc0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  injection _ha1 with _ _hb1
  replace _hb1 := _hb1.symm
  subst _hb1
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `nghttp2_hd_inflate_hd`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `nghttp2_hd_inflate_hd2`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def nghttp2_hd_inflate_hd_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Nghttp2.Lib.Hd.hdTU_fn_nghttp2_hd_inflate_hd.params.map (·.ty)
  retTy := Nghttp2.Lib.Hd.hdTU_fn_nghttp2_hd_inflate_hd.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat × BlockId × Nat × BitVec 64 × BitVec 32 × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int)), .ptr g.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.1 : Int)), .int .u64 g.2.2.2.2.2.2.2.2.1, .int .i32 g.2.2.2.2.2.2.2.2.2.1] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)), Val.ptr g.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.1 : Int)),  Val.ptr g.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.1 : Int)), Val.int IntKind.u64 g.2.2.2.2.2.2.2.2.1, Val.int IntKind.i32 g.2.2.2.2.2.2.2.2.2.1]
  post := fun _ _ rv => ⌜PCMRetCanon Nghttp2.Lib.Hd.hdTU_fn_nghttp2_hd_inflate_hd.retTy rv⌝

theorem nghttp2_hd_inflate_hd_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "nghttp2_hd_inflate_hd" ++ prog.globalEnv).lookup "nghttp2_hd_inflate_hd2" = none)
    (hce0 : enumConst? prog.tags "nghttp2_hd_inflate_hd2" = none)
    (hcp0 : prog.fnProtos "nghttp2_hd_inflate_hd2" = some ((PCMFnSpec.handed [(.ptr (.typedef "nghttp2_hd_inflater" (.structTy "nghttp2_hd_inflater"))), (.ptr (.typedef "nghttp2_nv" (.anonStruct [("name", (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), ("value", (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), ("namelen", (.typedef "size_t" (.int .u64))), ("valuelen", (.typedef "size_t" (.int .u64))), ("flags", (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))]))), (.ptr (.int .i32)), (.ptr (.const_ (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), (.typedef "size_t" (.int .u64)), (.int .i32)] false (.typedef "ssize_t" (.typedef "__ssize_t" (.int .i64))) P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "nghttp2_hd_inflater" (.structTy "nghttp2_hd_inflater"))), (.ptr (.typedef "nghttp2_nv" (.anonStruct [("name", (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), ("value", (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), ("namelen", (.typedef "size_t" (.int .u64))), ("valuelen", (.typedef "size_t" (.int .u64))), ("flags", (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))]))), (.ptr (.int .i32)), (.ptr (.const_ (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), (.typedef "size_t" (.int .u64)), (.int .i32)] false (.typedef "ssize_t" (.typedef "__ssize_t" (.int .i64))) P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "nghttp2_hd_inflater" (.structTy "nghttp2_hd_inflater"))), (.ptr (.typedef "nghttp2_nv" (.anonStruct [("name", (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), ("value", (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), ("namelen", (.typedef "size_t" (.int .u64))), ("valuelen", (.typedef "size_t" (.int .u64))), ("flags", (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))]))), (.ptr (.int .i32)), (.ptr (.const_ (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), (.typedef "size_t" (.int .u64)), (.int .i32)] false (.typedef "ssize_t" (.typedef "__ssize_t" (.int .i64))) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "nghttp2_hd_inflate_hd2" (PCMFnSpec.handed [(.ptr (.typedef "nghttp2_hd_inflater" (.structTy "nghttp2_hd_inflater"))), (.ptr (.typedef "nghttp2_nv" (.anonStruct [("name", (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), ("value", (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), ("namelen", (.typedef "size_t" (.int .u64))), ("valuelen", (.typedef "size_t" (.int .u64))), ("flags", (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))]))), (.ptr (.int .i32)), (.ptr (.const_ (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), (.typedef "size_t" (.int .u64)), (.int .i32)] false (.typedef "ssize_t" (.typedef "__ssize_t" (.int .i64))) P0)) :
    PCMBodyValid prog cfg ext n "nghttp2_hd_inflate_hd" Nghttp2.Lib.Hd.hdTU_fn_nghttp2_hd_inflate_hd (nghttp2_hd_inflate_hd_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, b2, o2, b3, o3, _x4, _x5, gc0⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2, _hlim3⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2 _hlim3
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 heq
  injection heq with _ha3 heq
  injection heq with _ha4 heq
  injection heq with _ha5 _
  subst _ha0
  subst _ha1
  subst _ha2
  subst _ha3
  injection _ha4 with _ _hb4
  replace _hb4 := _hb4.symm
  subst _hb4
  injection _ha5 with _ _hb5
  replace _hb5 := _hb5.symm
  subst _hb5
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `nghttp2_hd_inflate_hd2`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `nghttp2_hd_inflate_hd3`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def nghttp2_hd_inflate_hd2_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Nghttp2.Lib.Hd.hdTU_fn_nghttp2_hd_inflate_hd2.params.map (·.ty)
  retTy := Nghttp2.Lib.Hd.hdTU_fn_nghttp2_hd_inflate_hd2.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat × BlockId × Nat × BitVec 64 × BitVec 32 × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int)), .ptr g.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.1 : Int)), .int .u64 g.2.2.2.2.2.2.2.2.1, .int .i32 g.2.2.2.2.2.2.2.2.2.1] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)), Val.ptr g.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.1 : Int)),  Val.ptr g.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.1 : Int)), Val.int IntKind.u64 g.2.2.2.2.2.2.2.2.1, Val.int IntKind.i32 g.2.2.2.2.2.2.2.2.2.1]
  post := fun _ _ rv => ⌜PCMRetCanon Nghttp2.Lib.Hd.hdTU_fn_nghttp2_hd_inflate_hd2.retTy rv⌝

theorem nghttp2_hd_inflate_hd2_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "nghttp2_hd_inflate_hd2" ++ prog.globalEnv).lookup "nghttp2_hd_inflate_hd3" = none)
    (hce0 : enumConst? prog.tags "nghttp2_hd_inflate_hd3" = none)
    (hcp0 : prog.fnProtos "nghttp2_hd_inflate_hd3" = some ((PCMFnSpec.handed [(.ptr (.typedef "nghttp2_hd_inflater" (.structTy "nghttp2_hd_inflater"))), (.ptr (.typedef "nghttp2_nv" (.anonStruct [("name", (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), ("value", (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), ("namelen", (.typedef "size_t" (.int .u64))), ("valuelen", (.typedef "size_t" (.int .u64))), ("flags", (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))]))), (.ptr (.int .i32)), (.ptr (.const_ (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), (.typedef "size_t" (.int .u64)), (.int .i32)] false (.typedef "nghttp2_ssize" (.typedef "ptrdiff_t" (.int .i64))) P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "nghttp2_hd_inflater" (.structTy "nghttp2_hd_inflater"))), (.ptr (.typedef "nghttp2_nv" (.anonStruct [("name", (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), ("value", (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), ("namelen", (.typedef "size_t" (.int .u64))), ("valuelen", (.typedef "size_t" (.int .u64))), ("flags", (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))]))), (.ptr (.int .i32)), (.ptr (.const_ (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), (.typedef "size_t" (.int .u64)), (.int .i32)] false (.typedef "nghttp2_ssize" (.typedef "ptrdiff_t" (.int .i64))) P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "nghttp2_hd_inflater" (.structTy "nghttp2_hd_inflater"))), (.ptr (.typedef "nghttp2_nv" (.anonStruct [("name", (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), ("value", (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), ("namelen", (.typedef "size_t" (.int .u64))), ("valuelen", (.typedef "size_t" (.int .u64))), ("flags", (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))]))), (.ptr (.int .i32)), (.ptr (.const_ (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), (.typedef "size_t" (.int .u64)), (.int .i32)] false (.typedef "nghttp2_ssize" (.typedef "ptrdiff_t" (.int .i64))) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "nghttp2_hd_inflate_hd3" (PCMFnSpec.handed [(.ptr (.typedef "nghttp2_hd_inflater" (.structTy "nghttp2_hd_inflater"))), (.ptr (.typedef "nghttp2_nv" (.anonStruct [("name", (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), ("value", (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), ("namelen", (.typedef "size_t" (.int .u64))), ("valuelen", (.typedef "size_t" (.int .u64))), ("flags", (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))]))), (.ptr (.int .i32)), (.ptr (.const_ (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), (.typedef "size_t" (.int .u64)), (.int .i32)] false (.typedef "nghttp2_ssize" (.typedef "ptrdiff_t" (.int .i64))) P0)) :
    PCMBodyValid prog cfg ext n "nghttp2_hd_inflate_hd2" Nghttp2.Lib.Hd.hdTU_fn_nghttp2_hd_inflate_hd2 (nghttp2_hd_inflate_hd2_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, b2, o2, b3, o3, _x4, _x5, gc0⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2, _hlim3⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2 _hlim3
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 heq
  injection heq with _ha3 heq
  injection heq with _ha4 heq
  injection heq with _ha5 _
  subst _ha0
  subst _ha1
  subst _ha2
  subst _ha3
  injection _ha4 with _ _hb4
  replace _hb4 := _hb4.symm
  subst _hb4
  injection _ha5 with _ _hb5
  replace _hb5 := _hb5.symm
  subst _hb5
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `nghttp2_hd_inflate_new`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `nghttp2_hd_inflate_new2`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def nghttp2_hd_inflate_new_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Nghttp2.Lib.Hd.hdTU_fn_nghttp2_hd_inflate_new.params.map (·.ty)
  retTy := Nghttp2.Lib.Hd.hdTU_fn_nghttp2_hd_inflate_new.retTy
  ghost := BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.null]
  post := fun _ _ rv => ⌜PCMRetCanon Nghttp2.Lib.Hd.hdTU_fn_nghttp2_hd_inflate_new.retTy rv⌝

theorem nghttp2_hd_inflate_new_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "nghttp2_hd_inflate_new" ++ prog.globalEnv).lookup "nghttp2_hd_inflate_new2" = none)
    (hce0 : enumConst? prog.tags "nghttp2_hd_inflate_new2" = none)
    (hcp0 : prog.fnProtos "nghttp2_hd_inflate_new2" = some ((PCMFnSpec.handed [(.ptr (.ptr (.typedef "nghttp2_hd_inflater" (.structTy "nghttp2_hd_inflater")))), (.ptr (.typedef "nghttp2_mem" (.anonStruct [("mem_user_data", (.ptr .void)), ("malloc", (.typedef "nghttp2_malloc" (.fnPtr (.ptr .void) [(.typedef "size_t" (.int .u64)), (.ptr .void)] false))), ("free", (.typedef "nghttp2_free" (.fnPtr .void [(.ptr .void), (.ptr .void)] false))), ("calloc", (.typedef "nghttp2_calloc" (.fnPtr (.ptr .void) [(.typedef "size_t" (.int .u64)), (.typedef "size_t" (.int .u64)), (.ptr .void)] false))), ("realloc", (.typedef "nghttp2_realloc" (.fnPtr (.ptr .void) [(.ptr .void), (.typedef "size_t" (.int .u64)), (.ptr .void)] false)))])))] false (.int .i32) P0).retTy, (PCMFnSpec.handed [(.ptr (.ptr (.typedef "nghttp2_hd_inflater" (.structTy "nghttp2_hd_inflater")))), (.ptr (.typedef "nghttp2_mem" (.anonStruct [("mem_user_data", (.ptr .void)), ("malloc", (.typedef "nghttp2_malloc" (.fnPtr (.ptr .void) [(.typedef "size_t" (.int .u64)), (.ptr .void)] false))), ("free", (.typedef "nghttp2_free" (.fnPtr .void [(.ptr .void), (.ptr .void)] false))), ("calloc", (.typedef "nghttp2_calloc" (.fnPtr (.ptr .void) [(.typedef "size_t" (.int .u64)), (.typedef "size_t" (.int .u64)), (.ptr .void)] false))), ("realloc", (.typedef "nghttp2_realloc" (.fnPtr (.ptr .void) [(.ptr .void), (.typedef "size_t" (.int .u64)), (.ptr .void)] false)))])))] false (.int .i32) P0).paramTys, (PCMFnSpec.handed [(.ptr (.ptr (.typedef "nghttp2_hd_inflater" (.structTy "nghttp2_hd_inflater")))), (.ptr (.typedef "nghttp2_mem" (.anonStruct [("mem_user_data", (.ptr .void)), ("malloc", (.typedef "nghttp2_malloc" (.fnPtr (.ptr .void) [(.typedef "size_t" (.int .u64)), (.ptr .void)] false))), ("free", (.typedef "nghttp2_free" (.fnPtr .void [(.ptr .void), (.ptr .void)] false))), ("calloc", (.typedef "nghttp2_calloc" (.fnPtr (.ptr .void) [(.typedef "size_t" (.int .u64)), (.typedef "size_t" (.int .u64)), (.ptr .void)] false))), ("realloc", (.typedef "nghttp2_realloc" (.fnPtr (.ptr .void) [(.ptr .void), (.typedef "size_t" (.int .u64)), (.ptr .void)] false)))])))] false (.int .i32) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "nghttp2_hd_inflate_new2" (PCMFnSpec.handed [(.ptr (.ptr (.typedef "nghttp2_hd_inflater" (.structTy "nghttp2_hd_inflater")))), (.ptr (.typedef "nghttp2_mem" (.anonStruct [("mem_user_data", (.ptr .void)), ("malloc", (.typedef "nghttp2_malloc" (.fnPtr (.ptr .void) [(.typedef "size_t" (.int .u64)), (.ptr .void)] false))), ("free", (.typedef "nghttp2_free" (.fnPtr .void [(.ptr .void), (.ptr .void)] false))), ("calloc", (.typedef "nghttp2_calloc" (.fnPtr (.ptr .void) [(.typedef "size_t" (.int .u64)), (.typedef "size_t" (.int .u64)), (.ptr .void)] false))), ("realloc", (.typedef "nghttp2_realloc" (.fnPtr (.ptr .void) [(.ptr .void), (.typedef "size_t" (.int .u64)), (.ptr .void)] false)))])))] false (.int .i32) P0)) :
    PCMBodyValid prog cfg ext n "nghttp2_hd_inflate_new" Nghttp2.Lib.Hd.hdTU_fn_nghttp2_hd_inflate_new (nghttp2_hd_inflate_new_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, gc0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `value_eq`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `memeq`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def value_eq_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Nghttp2.Lib.Hd.hdTU_fn_value_eq.params.map (·.ty)
  retTy := Nghttp2.Lib.Hd.hdTU_fn_value_eq.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat × Frac × Val × BitVec 64 × Val × BitVec 64 × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 + 8 < ptrDiffLimit ∧ g.2.2.2.1 + 24 < ptrDiffLimit ∧ g.2.2.2.2.2.1 + 24 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.2.2.2.2.1 (.ptr (.typedef "nghttp2_rcbuf" (.structTy "nghttp2_rcbuf"))) (.ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int))) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 8) g.2.2.2.2.2.2.1 (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))) g.2.2.2.2.2.2.2.1 ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 24) g.2.2.2.2.2.2.1 (.typedef "size_t" (.int .u64)) (.int .u64 g.2.2.2.2.2.2.2.2.1) ∗
    PointsTo tags g.2.2.2.2.1 (g.2.2.2.2.2.1 + 16) g.2.2.2.2.2.2.1 (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))) g.2.2.2.2.2.2.2.2.2.1 ∗
    PointsTo tags g.2.2.2.2.1 (g.2.2.2.2.2.1 + 24) g.2.2.2.2.2.2.1 (.typedef "size_t" (.int .u64)) (.int .u64 g.2.2.2.2.2.2.2.2.2.2.1) ∗
    P0 g.2.2.2.2.2.2.2.2.2.2.2 [g.2.2.2.2.2.2.2.2.2.1, g.2.2.2.2.2.2.2.1, Val.int IntKind.u64 g.2.2.2.2.2.2.2.2.1]
  post := fun _ _ rv => ⌜PCMRetCanon Nghttp2.Lib.Hd.hdTU_fn_value_eq.retTy rv⌝

theorem value_eq_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "value_eq" ++ prog.globalEnv).lookup "memeq" = none)
    (hce0 : enumConst? prog.tags "memeq" = none)
    (hcp0 : prog.fnProtos "memeq" = some ((PCMFnSpec.handed [(.ptr (.const_ .void)), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64))] false (.int .i32) P0).retTy, (PCMFnSpec.handed [(.ptr (.const_ .void)), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64))] false (.int .i32) P0).paramTys, (PCMFnSpec.handed [(.ptr (.const_ .void)), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64))] false (.int .i32) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "memeq" (PCMFnSpec.handed [(.ptr (.const_ .void)), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64))] false (.int .i32) P0))
    (hfl0 : fieldLayout? prog.tags (.anonStruct [("name", (.ptr (.typedef "nghttp2_rcbuf" (.structTy "nghttp2_rcbuf")))), ("value", (.ptr (.typedef "nghttp2_rcbuf" (.structTy "nghttp2_rcbuf")))), ("token", (.typedef "int32_t" (.typedef "__int32_t" (.int .i32)))), ("flags", (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))]) "value" = some (8, (.ptr (.typedef "nghttp2_rcbuf" (.structTy "nghttp2_rcbuf")))))
    (hfl1 : fieldLayout? prog.tags (.structTy "nghttp2_rcbuf") "len" = some (24, (.typedef "size_t" (.int .u64))))
    (hfl2 : fieldLayout? prog.tags (.anonStruct [("name", (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), ("value", (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), ("namelen", (.typedef "size_t" (.int .u64))), ("valuelen", (.typedef "size_t" (.int .u64))), ("flags", (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))]) "valuelen" = some (24, (.typedef "size_t" (.int .u64))))
    (hfl3 : fieldLayout? prog.tags (.structTy "nghttp2_rcbuf") "base" = some (16, (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))
    (hfl4 : fieldLayout? prog.tags (.anonStruct [("name", (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), ("value", (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), ("namelen", (.typedef "size_t" (.int .u64))), ("valuelen", (.typedef "size_t" (.int .u64))), ("flags", (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))]) "value" = some (8, (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))) :
    PCMBodyValid prog cfg ext n "value_eq" Nghttp2.Lib.Hd.hdTU_fn_value_eq (value_eq_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, b2, o2, q, v4, v2, v3, v1, gc0⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  subst _ha1
  pcm_run

end

end Nghttp2.Proof.Inferred2.LibHd

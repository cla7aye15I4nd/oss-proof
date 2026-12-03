import Nghttp2.Code.lib.«nghttp2_hd.c»
import SepLogic.PCM.AutoSegment

/-!
# `lib/nghttp2_hd.c`: bodies proved under an inferred footprint

`entry_room`, `hd_inflate_set_huffman_encoded`, `nghttp2_hd_deflate_get_dynamic_table_size`,
`nghttp2_hd_deflate_get_max_dynamic_table_size`, `nghttp2_hd_inflate_get_dynamic_table_size`,
`nghttp2_hd_inflate_get_max_dynamic_table_size`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. The specification owns the cells the body touches and assumes
every pointer it dereferences valid and the cells disjoint, as its docstring says; the struct
layouts it uses are hypotheses. The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`Nghttp2/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace Nghttp2.Proof.Inferred.LibHd

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `entry_room`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def entry_room_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := Nghttp2.Lib.Hd.hdTU_fn_entry_room.params.map (·.ty)
  retTy := Nghttp2.Lib.Hd.hdTU_fn_entry_room.retTy
  ghost := BitVec 64 × BitVec 64
  pre := fun g args =>
    ⌜args = [.int .u64 g.1, .int .u64 g.2]⌝
  post := fun _ _ rv => ⌜PCMRetCanon Nghttp2.Lib.Hd.hdTU_fn_entry_room.retTy rv⌝

theorem entry_room_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "entry_room" Nghttp2.Lib.Hd.hdTU_fn_entry_room (entry_room_inferred_spec prog.tags) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `hd_inflate_set_huffman_encoded`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def hd_inflate_set_huffman_encoded_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Nghttp2.Lib.Hd.hdTU_fn_hd_inflate_set_huffman_encoded.params.map (·.ty)
  retTy := Nghttp2.Lib.Hd.hdTU_fn_hd_inflate_set_huffman_encoded.retTy
  ghost := BlockId × Nat × BlockId × Nat × Frac × BitVec 8
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 + 232 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 232) (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 0) g.2.2.2.2.1 (.const_ (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))) (.int .u8 g.2.2.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon Nghttp2.Lib.Hd.hdTU_fn_hd_inflate_set_huffman_encoded.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 232) (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 0) g.2.2.2.2.1 (.const_ (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))) (.int .u8 g.2.2.2.2.2)

theorem hd_inflate_set_huffman_encoded_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "nghttp2_hd_inflater") "huffman_encoded" = some (232, (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))) :
    PCMBodyValid prog cfg ext n "hd_inflate_set_huffman_encoded" Nghttp2.Lib.Hd.hdTU_fn_hd_inflate_set_huffman_encoded (hd_inflate_set_huffman_encoded_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, q, v0⟩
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

/-- `nghttp2_hd_deflate_get_dynamic_table_size`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def nghttp2_hd_deflate_get_dynamic_table_size_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Nghttp2.Lib.Hd.hdTU_fn_nghttp2_hd_deflate_get_dynamic_table_size.params.map (·.ty)
  retTy := Nghttp2.Lib.Hd.hdTU_fn_nghttp2_hd_deflate_get_dynamic_table_size.retTy
  ghost := BlockId × Nat × Frac × BitVec 64
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 40 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 40) g.2.2.1 (.typedef "size_t" (.int .u64)) (.int .u64 g.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon Nghttp2.Lib.Hd.hdTU_fn_nghttp2_hd_deflate_get_dynamic_table_size.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 40) g.2.2.1 (.typedef "size_t" (.int .u64)) (.int .u64 g.2.2.2)

theorem nghttp2_hd_deflate_get_dynamic_table_size_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "nghttp2_hd_deflater") "ctx" = some (0, (.typedef "nghttp2_hd_context" (.anonStruct [("hd_table", (.typedef "nghttp2_hd_ringbuf" (.anonStruct [("buffer", (.ptr (.ptr (.typedef "nghttp2_hd_entry" (.structTy "nghttp2_hd_entry"))))), ("mask", (.typedef "size_t" (.int .u64))), ("first", (.typedef "size_t" (.int .u64))), ("len", (.typedef "size_t" (.int .u64)))]))), ("mem", (.ptr (.typedef "nghttp2_mem" (.anonStruct [("mem_user_data", (.ptr .void)), ("malloc", (.typedef "nghttp2_malloc" (.fnPtr (.ptr .void) [(.typedef "size_t" (.int .u64)), (.ptr .void)] false))), ("free", (.typedef "nghttp2_free" (.fnPtr .void [(.ptr .void), (.ptr .void)] false))), ("calloc", (.typedef "nghttp2_calloc" (.fnPtr (.ptr .void) [(.typedef "size_t" (.int .u64)), (.typedef "size_t" (.int .u64)), (.ptr .void)] false))), ("realloc", (.typedef "nghttp2_realloc" (.fnPtr (.ptr .void) [(.ptr .void), (.typedef "size_t" (.int .u64)), (.ptr .void)] false)))])))), ("hd_table_bufsize", (.typedef "size_t" (.int .u64))), ("hd_table_bufsize_max", (.typedef "size_t" (.int .u64))), ("next_seq", (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))), ("bad", (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))]))))
    (hfl1 : fieldLayout? prog.tags (.anonStruct [("hd_table", (.typedef "nghttp2_hd_ringbuf" (.anonStruct [("buffer", (.ptr (.ptr (.typedef "nghttp2_hd_entry" (.structTy "nghttp2_hd_entry"))))), ("mask", (.typedef "size_t" (.int .u64))), ("first", (.typedef "size_t" (.int .u64))), ("len", (.typedef "size_t" (.int .u64)))]))), ("mem", (.ptr (.typedef "nghttp2_mem" (.anonStruct [("mem_user_data", (.ptr .void)), ("malloc", (.typedef "nghttp2_malloc" (.fnPtr (.ptr .void) [(.typedef "size_t" (.int .u64)), (.ptr .void)] false))), ("free", (.typedef "nghttp2_free" (.fnPtr .void [(.ptr .void), (.ptr .void)] false))), ("calloc", (.typedef "nghttp2_calloc" (.fnPtr (.ptr .void) [(.typedef "size_t" (.int .u64)), (.typedef "size_t" (.int .u64)), (.ptr .void)] false))), ("realloc", (.typedef "nghttp2_realloc" (.fnPtr (.ptr .void) [(.ptr .void), (.typedef "size_t" (.int .u64)), (.ptr .void)] false)))])))), ("hd_table_bufsize", (.typedef "size_t" (.int .u64))), ("hd_table_bufsize_max", (.typedef "size_t" (.int .u64))), ("next_seq", (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))), ("bad", (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))]) "hd_table_bufsize" = some (40, (.typedef "size_t" (.int .u64)))) :
    PCMBodyValid prog cfg ext n "nghttp2_hd_deflate_get_dynamic_table_size" Nghttp2.Lib.Hd.hdTU_fn_nghttp2_hd_deflate_get_dynamic_table_size (nghttp2_hd_deflate_get_dynamic_table_size_inferred_spec prog.tags) := by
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

/-- `nghttp2_hd_deflate_get_max_dynamic_table_size`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def nghttp2_hd_deflate_get_max_dynamic_table_size_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Nghttp2.Lib.Hd.hdTU_fn_nghttp2_hd_deflate_get_max_dynamic_table_size.params.map (·.ty)
  retTy := Nghttp2.Lib.Hd.hdTU_fn_nghttp2_hd_deflate_get_max_dynamic_table_size.retTy
  ghost := BlockId × Nat × Frac × BitVec 64
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 48 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 48) g.2.2.1 (.typedef "size_t" (.int .u64)) (.int .u64 g.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon Nghttp2.Lib.Hd.hdTU_fn_nghttp2_hd_deflate_get_max_dynamic_table_size.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 48) g.2.2.1 (.typedef "size_t" (.int .u64)) (.int .u64 g.2.2.2)

theorem nghttp2_hd_deflate_get_max_dynamic_table_size_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "nghttp2_hd_deflater") "ctx" = some (0, (.typedef "nghttp2_hd_context" (.anonStruct [("hd_table", (.typedef "nghttp2_hd_ringbuf" (.anonStruct [("buffer", (.ptr (.ptr (.typedef "nghttp2_hd_entry" (.structTy "nghttp2_hd_entry"))))), ("mask", (.typedef "size_t" (.int .u64))), ("first", (.typedef "size_t" (.int .u64))), ("len", (.typedef "size_t" (.int .u64)))]))), ("mem", (.ptr (.typedef "nghttp2_mem" (.anonStruct [("mem_user_data", (.ptr .void)), ("malloc", (.typedef "nghttp2_malloc" (.fnPtr (.ptr .void) [(.typedef "size_t" (.int .u64)), (.ptr .void)] false))), ("free", (.typedef "nghttp2_free" (.fnPtr .void [(.ptr .void), (.ptr .void)] false))), ("calloc", (.typedef "nghttp2_calloc" (.fnPtr (.ptr .void) [(.typedef "size_t" (.int .u64)), (.typedef "size_t" (.int .u64)), (.ptr .void)] false))), ("realloc", (.typedef "nghttp2_realloc" (.fnPtr (.ptr .void) [(.ptr .void), (.typedef "size_t" (.int .u64)), (.ptr .void)] false)))])))), ("hd_table_bufsize", (.typedef "size_t" (.int .u64))), ("hd_table_bufsize_max", (.typedef "size_t" (.int .u64))), ("next_seq", (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))), ("bad", (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))]))))
    (hfl1 : fieldLayout? prog.tags (.anonStruct [("hd_table", (.typedef "nghttp2_hd_ringbuf" (.anonStruct [("buffer", (.ptr (.ptr (.typedef "nghttp2_hd_entry" (.structTy "nghttp2_hd_entry"))))), ("mask", (.typedef "size_t" (.int .u64))), ("first", (.typedef "size_t" (.int .u64))), ("len", (.typedef "size_t" (.int .u64)))]))), ("mem", (.ptr (.typedef "nghttp2_mem" (.anonStruct [("mem_user_data", (.ptr .void)), ("malloc", (.typedef "nghttp2_malloc" (.fnPtr (.ptr .void) [(.typedef "size_t" (.int .u64)), (.ptr .void)] false))), ("free", (.typedef "nghttp2_free" (.fnPtr .void [(.ptr .void), (.ptr .void)] false))), ("calloc", (.typedef "nghttp2_calloc" (.fnPtr (.ptr .void) [(.typedef "size_t" (.int .u64)), (.typedef "size_t" (.int .u64)), (.ptr .void)] false))), ("realloc", (.typedef "nghttp2_realloc" (.fnPtr (.ptr .void) [(.ptr .void), (.typedef "size_t" (.int .u64)), (.ptr .void)] false)))])))), ("hd_table_bufsize", (.typedef "size_t" (.int .u64))), ("hd_table_bufsize_max", (.typedef "size_t" (.int .u64))), ("next_seq", (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))), ("bad", (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))]) "hd_table_bufsize_max" = some (48, (.typedef "size_t" (.int .u64)))) :
    PCMBodyValid prog cfg ext n "nghttp2_hd_deflate_get_max_dynamic_table_size" Nghttp2.Lib.Hd.hdTU_fn_nghttp2_hd_deflate_get_max_dynamic_table_size (nghttp2_hd_deflate_get_max_dynamic_table_size_inferred_spec prog.tags) := by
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

/-- `nghttp2_hd_inflate_get_dynamic_table_size`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def nghttp2_hd_inflate_get_dynamic_table_size_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Nghttp2.Lib.Hd.hdTU_fn_nghttp2_hd_inflate_get_dynamic_table_size.params.map (·.ty)
  retTy := Nghttp2.Lib.Hd.hdTU_fn_nghttp2_hd_inflate_get_dynamic_table_size.retTy
  ghost := BlockId × Nat × Frac × BitVec 64
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 40 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 40) g.2.2.1 (.typedef "size_t" (.int .u64)) (.int .u64 g.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon Nghttp2.Lib.Hd.hdTU_fn_nghttp2_hd_inflate_get_dynamic_table_size.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 40) g.2.2.1 (.typedef "size_t" (.int .u64)) (.int .u64 g.2.2.2)

theorem nghttp2_hd_inflate_get_dynamic_table_size_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "nghttp2_hd_inflater") "ctx" = some (0, (.typedef "nghttp2_hd_context" (.anonStruct [("hd_table", (.typedef "nghttp2_hd_ringbuf" (.anonStruct [("buffer", (.ptr (.ptr (.typedef "nghttp2_hd_entry" (.structTy "nghttp2_hd_entry"))))), ("mask", (.typedef "size_t" (.int .u64))), ("first", (.typedef "size_t" (.int .u64))), ("len", (.typedef "size_t" (.int .u64)))]))), ("mem", (.ptr (.typedef "nghttp2_mem" (.anonStruct [("mem_user_data", (.ptr .void)), ("malloc", (.typedef "nghttp2_malloc" (.fnPtr (.ptr .void) [(.typedef "size_t" (.int .u64)), (.ptr .void)] false))), ("free", (.typedef "nghttp2_free" (.fnPtr .void [(.ptr .void), (.ptr .void)] false))), ("calloc", (.typedef "nghttp2_calloc" (.fnPtr (.ptr .void) [(.typedef "size_t" (.int .u64)), (.typedef "size_t" (.int .u64)), (.ptr .void)] false))), ("realloc", (.typedef "nghttp2_realloc" (.fnPtr (.ptr .void) [(.ptr .void), (.typedef "size_t" (.int .u64)), (.ptr .void)] false)))])))), ("hd_table_bufsize", (.typedef "size_t" (.int .u64))), ("hd_table_bufsize_max", (.typedef "size_t" (.int .u64))), ("next_seq", (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))), ("bad", (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))]))))
    (hfl1 : fieldLayout? prog.tags (.anonStruct [("hd_table", (.typedef "nghttp2_hd_ringbuf" (.anonStruct [("buffer", (.ptr (.ptr (.typedef "nghttp2_hd_entry" (.structTy "nghttp2_hd_entry"))))), ("mask", (.typedef "size_t" (.int .u64))), ("first", (.typedef "size_t" (.int .u64))), ("len", (.typedef "size_t" (.int .u64)))]))), ("mem", (.ptr (.typedef "nghttp2_mem" (.anonStruct [("mem_user_data", (.ptr .void)), ("malloc", (.typedef "nghttp2_malloc" (.fnPtr (.ptr .void) [(.typedef "size_t" (.int .u64)), (.ptr .void)] false))), ("free", (.typedef "nghttp2_free" (.fnPtr .void [(.ptr .void), (.ptr .void)] false))), ("calloc", (.typedef "nghttp2_calloc" (.fnPtr (.ptr .void) [(.typedef "size_t" (.int .u64)), (.typedef "size_t" (.int .u64)), (.ptr .void)] false))), ("realloc", (.typedef "nghttp2_realloc" (.fnPtr (.ptr .void) [(.ptr .void), (.typedef "size_t" (.int .u64)), (.ptr .void)] false)))])))), ("hd_table_bufsize", (.typedef "size_t" (.int .u64))), ("hd_table_bufsize_max", (.typedef "size_t" (.int .u64))), ("next_seq", (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))), ("bad", (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))]) "hd_table_bufsize" = some (40, (.typedef "size_t" (.int .u64)))) :
    PCMBodyValid prog cfg ext n "nghttp2_hd_inflate_get_dynamic_table_size" Nghttp2.Lib.Hd.hdTU_fn_nghttp2_hd_inflate_get_dynamic_table_size (nghttp2_hd_inflate_get_dynamic_table_size_inferred_spec prog.tags) := by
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

/-- `nghttp2_hd_inflate_get_max_dynamic_table_size`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def nghttp2_hd_inflate_get_max_dynamic_table_size_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Nghttp2.Lib.Hd.hdTU_fn_nghttp2_hd_inflate_get_max_dynamic_table_size.params.map (·.ty)
  retTy := Nghttp2.Lib.Hd.hdTU_fn_nghttp2_hd_inflate_get_max_dynamic_table_size.retTy
  ghost := BlockId × Nat × Frac × BitVec 64
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 48 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 48) g.2.2.1 (.typedef "size_t" (.int .u64)) (.int .u64 g.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon Nghttp2.Lib.Hd.hdTU_fn_nghttp2_hd_inflate_get_max_dynamic_table_size.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 48) g.2.2.1 (.typedef "size_t" (.int .u64)) (.int .u64 g.2.2.2)

theorem nghttp2_hd_inflate_get_max_dynamic_table_size_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "nghttp2_hd_inflater") "ctx" = some (0, (.typedef "nghttp2_hd_context" (.anonStruct [("hd_table", (.typedef "nghttp2_hd_ringbuf" (.anonStruct [("buffer", (.ptr (.ptr (.typedef "nghttp2_hd_entry" (.structTy "nghttp2_hd_entry"))))), ("mask", (.typedef "size_t" (.int .u64))), ("first", (.typedef "size_t" (.int .u64))), ("len", (.typedef "size_t" (.int .u64)))]))), ("mem", (.ptr (.typedef "nghttp2_mem" (.anonStruct [("mem_user_data", (.ptr .void)), ("malloc", (.typedef "nghttp2_malloc" (.fnPtr (.ptr .void) [(.typedef "size_t" (.int .u64)), (.ptr .void)] false))), ("free", (.typedef "nghttp2_free" (.fnPtr .void [(.ptr .void), (.ptr .void)] false))), ("calloc", (.typedef "nghttp2_calloc" (.fnPtr (.ptr .void) [(.typedef "size_t" (.int .u64)), (.typedef "size_t" (.int .u64)), (.ptr .void)] false))), ("realloc", (.typedef "nghttp2_realloc" (.fnPtr (.ptr .void) [(.ptr .void), (.typedef "size_t" (.int .u64)), (.ptr .void)] false)))])))), ("hd_table_bufsize", (.typedef "size_t" (.int .u64))), ("hd_table_bufsize_max", (.typedef "size_t" (.int .u64))), ("next_seq", (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))), ("bad", (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))]))))
    (hfl1 : fieldLayout? prog.tags (.anonStruct [("hd_table", (.typedef "nghttp2_hd_ringbuf" (.anonStruct [("buffer", (.ptr (.ptr (.typedef "nghttp2_hd_entry" (.structTy "nghttp2_hd_entry"))))), ("mask", (.typedef "size_t" (.int .u64))), ("first", (.typedef "size_t" (.int .u64))), ("len", (.typedef "size_t" (.int .u64)))]))), ("mem", (.ptr (.typedef "nghttp2_mem" (.anonStruct [("mem_user_data", (.ptr .void)), ("malloc", (.typedef "nghttp2_malloc" (.fnPtr (.ptr .void) [(.typedef "size_t" (.int .u64)), (.ptr .void)] false))), ("free", (.typedef "nghttp2_free" (.fnPtr .void [(.ptr .void), (.ptr .void)] false))), ("calloc", (.typedef "nghttp2_calloc" (.fnPtr (.ptr .void) [(.typedef "size_t" (.int .u64)), (.typedef "size_t" (.int .u64)), (.ptr .void)] false))), ("realloc", (.typedef "nghttp2_realloc" (.fnPtr (.ptr .void) [(.ptr .void), (.typedef "size_t" (.int .u64)), (.ptr .void)] false)))])))), ("hd_table_bufsize", (.typedef "size_t" (.int .u64))), ("hd_table_bufsize_max", (.typedef "size_t" (.int .u64))), ("next_seq", (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))), ("bad", (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))]) "hd_table_bufsize_max" = some (48, (.typedef "size_t" (.int .u64)))) :
    PCMBodyValid prog cfg ext n "nghttp2_hd_inflate_get_max_dynamic_table_size" Nghttp2.Lib.Hd.hdTU_fn_nghttp2_hd_inflate_get_max_dynamic_table_size (nghttp2_hd_inflate_get_max_dynamic_table_size_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, q, v0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

end Nghttp2.Proof.Inferred.LibHd

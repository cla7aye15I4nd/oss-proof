import VCGen.StructAt
import Zlib.Proof.Core.ProgLookupAll

/-!
# Verified Struct Schemas & Lenses for All Zlib ABI Structs (`Zlib.Proof.ZlibStructs`)

Provides `StructSchema`, `StructLayoutOK` (over `(progOfTUs Zlib.allFiles).tags`),
`InitLibzProps` / `InitLibzAllProps` wrappers, `ArraySlice` projections, and `.member`
embedded-struct projections for all 11 zlib structs plus `codeCTy`:
`z_stream_s`, `gz_header_s`, `code`, `codeCTy`, `ct_data_s`, `static_tree_desc_s`,
`tree_desc_s`, `config_s`, `gzFile_s`, `inflate_state`, `internal_state`, and `gz_state`.
-/

namespace Zlib.Proof

open C99 Machine C99.Sem C99.Proof VCGen

private theorem forall_mem_cons {α : Type _} {P : α → Prop} {x : α} {xs : List α}
    (hx : P x) (hxs : ∀ y ∈ xs, P y) : ∀ y ∈ x :: xs, P y := by
  intro y hy
  rcases List.mem_cons.mp hy with rfl | hmem
  · exact hx
  · exact hxs y hmem

private theorem forall_mem_nil {α : Type _} {P : α → Prop} : ∀ y ∈ ([] : List α), P y :=
  fun _ hy => by cases hy

/-! ## 1. `StructSchema` Definitions -/

def zStreamSchema : StructSchema where
  ty := .structTy "z_stream_s"
  size := 112
  align := 8
  fields := [
    ⟨"next_in", 0, .ptr (.const_ (.typedef "Bytef" (.typedef "Byte" (.int .u8)))), 8, 8⟩,
    ⟨"avail_in", 8, .typedef "uInt" (.int .u32), 4, 4⟩,
    ⟨"total_in", 16, .typedef "uLong" (.int .u64), 8, 8⟩,
    ⟨"next_out", 24, .ptr (.typedef "Bytef" (.typedef "Byte" (.int .u8))), 8, 8⟩,
    ⟨"avail_out", 32, .typedef "uInt" (.int .u32), 4, 4⟩,
    ⟨"total_out", 40, .typedef "uLong" (.int .u64), 8, 8⟩,
    ⟨"msg", 48, .ptr (.const_ (.int .i8)), 8, 8⟩,
    ⟨"state", 56, .ptr (.structTy "internal_state"), 8, 8⟩,
    ⟨"zalloc", 64, .typedef "alloc_func" (.fnPtr (.typedef "voidpf" (.ptr .void))
        [.typedef "voidpf" (.ptr .void), .typedef "uInt" (.int .u32), .typedef "uInt" (.int .u32)] false), 8, 8⟩,
    ⟨"zfree", 72, .typedef "free_func" (.fnPtr .void
        [.typedef "voidpf" (.ptr .void), .typedef "voidpf" (.ptr .void)] false), 8, 8⟩,
    ⟨"opaque", 80, .typedef "voidpf" (.ptr .void), 8, 8⟩,
    ⟨"data_type", 88, .int .i32, 4, 4⟩,
    ⟨"adler", 96, .typedef "uLong" (.int .u64), 8, 8⟩,
    ⟨"reserved", 104, .typedef "uLong" (.int .u64), 8, 8⟩
  ]

def gzHeaderSchema : StructSchema where
  ty := .structTy "gz_header_s"
  size := 80
  align := 8
  fields := [
    ⟨"text", 0, .int .i32, 4, 4⟩,
    ⟨"time", 8, .typedef "uLong" (.int .u64), 8, 8⟩,
    ⟨"xflags", 16, .int .i32, 4, 4⟩,
    ⟨"os", 20, .int .i32, 4, 4⟩,
    ⟨"extra", 24, .ptr (.typedef "Bytef" (.typedef "Byte" (.int .u8))), 8, 8⟩,
    ⟨"extra_len", 32, .typedef "uInt" (.int .u32), 4, 4⟩,
    ⟨"extra_max", 36, .typedef "uInt" (.int .u32), 4, 4⟩,
    ⟨"name", 40, .ptr (.typedef "Bytef" (.typedef "Byte" (.int .u8))), 8, 8⟩,
    ⟨"name_max", 48, .typedef "uInt" (.int .u32), 4, 4⟩,
    ⟨"comment", 56, .ptr (.typedef "Bytef" (.typedef "Byte" (.int .u8))), 8, 8⟩,
    ⟨"comm_max", 64, .typedef "uInt" (.int .u32), 4, 4⟩,
    ⟨"hcrc", 68, .int .i32, 4, 4⟩,
    ⟨"done", 72, .int .i32, 4, 4⟩
  ]

/-- Tag-based schema for `struct code` (`CTy.structTy "code"`).
Note: `zlib`'s `inftrees.h` defines `typedef struct { ... } code;`, so `inflate_state` fields
(`lencode`, `distcode`, `next`, `codes`) have type `codeCTy` (`CTy.typedef "code" (CTy.anonStruct ...)`),
NOT `CTy.structTy "code"`. Use `codeCTySchema` / `codeCTyLayoutOK` when working with
`inflateState_codes_slice` or `inflate_state` code pointers. -/
def codeSchema : StructSchema where
  ty := .structTy "code"
  size := 4
  align := 2
  fields := [
    ⟨"op", 0, .int .u8, 1, 1⟩,
    ⟨"bits", 1, .int .u8, 1, 1⟩,
    ⟨"val", 2, .int .u16, 2, 2⟩
  ]

/-- Canonical schema for zlib's `code` typedef (`codeCTy = CTy.typedef "code" (CTy.anonStruct ...)`).
Always use `codeCTySchema` (with `codeCTyLayoutOK`) — NOT `codeSchema` — for
`ArraySlice.elemStructAt` on `inflateState_codes_slice` and for `StructAt` on
`inflate_state.lencode` / `distcode` / `next` pointers. -/
def codeCTySchema : StructSchema where
  ty := codeCTy
  size := 4
  align := 2
  fields := codeSchema.fields

def ctDataSchema : StructSchema where
  ty := .structTy "ct_data_s"
  size := 4
  align := 2
  fields := [
    ⟨"fc", 0, ctDataFcUnionTy, 2, 2⟩,
    ⟨"dl", 2, ctDataDlUnionTy, 2, 2⟩
  ]

def staticTreeDescSchema : StructSchema where
  ty := .structTy "static_tree_desc_s"
  size := 32
  align := 8
  fields := [
    ⟨"static_tree", 0, .ptr ctDataConstTy, 8, 8⟩,
    ⟨"extra_bits", 8, .ptr (.const_ (.typedef "intf" (.int .i32))), 8, 8⟩,
    ⟨"extra_base", 16, .int .i32, 4, 4⟩,
    ⟨"elems", 20, .int .i32, 4, 4⟩,
    ⟨"max_length", 24, .int .i32, 4, 4⟩
  ]

def treeDescSchema : StructSchema where
  ty := .structTy "tree_desc_s"
  size := 24
  align := 8
  fields := [
    ⟨"dyn_tree", 0, .ptr ctDataCTy, 8, 8⟩,
    ⟨"max_code", 8, .int .i32, 4, 4⟩,
    ⟨"stat_desc", 16, .ptr (.const_ (.typedef "static_tree_desc" (.structTy "static_tree_desc_s"))), 8, 8⟩
  ]

def configSchema : StructSchema where
  ty := .structTy "config_s"
  size := 16
  align := 8
  fields := [
    ⟨"good_length", 0, .typedef "ush" (.int .u16), 2, 2⟩,
    ⟨"max_lazy", 2, .typedef "ush" (.int .u16), 2, 2⟩,
    ⟨"nice_length", 4, .typedef "ush" (.int .u16), 2, 2⟩,
    ⟨"max_chain", 6, .typedef "ush" (.int .u16), 2, 2⟩,
    ⟨"func", 8, .typedef "compress_func" (.fnPtr (.typedef "block_state" (.int .u32))
        [.ptr (.typedef "deflate_state" (.structTy "internal_state")), .int .i32] false), 8, 8⟩
  ]

def gzFileSchema : StructSchema where
  ty := .structTy "gzFile_s"
  size := 24
  align := 8
  fields := [
    ⟨"have", 0, .int .u32, 4, 4⟩,
    ⟨"next", 8, .ptr (.int .u8), 8, 8⟩,
    ⟨"pos", 16, .typedef "z_off64_t" (.int .i64), 8, 8⟩
  ]

def inflateStateSchema : StructSchema where
  ty := .structTy "inflate_state"
  size := 8328
  align := 8
  fields := [
    ⟨"strm", 0, .typedef "z_streamp" (.ptr (.typedef "z_stream" (.structTy "z_stream_s"))), 8, 8⟩,
    ⟨"mode", 8, .typedef "inflate_mode" (.int .u32), 4, 4⟩,
    ⟨"last", 12, .int .i32, 4, 4⟩,
    ⟨"wrap", 16, .int .i32, 4, 4⟩,
    ⟨"reqwrap", 20, .int .i32, 4, 4⟩,
    ⟨"havedict", 24, .int .i32, 4, 4⟩,
    ⟨"flags", 28, .int .i32, 4, 4⟩,
    ⟨"dmax", 32, .int .u32, 4, 4⟩,
    ⟨"check", 40, .int .u64, 8, 8⟩,
    ⟨"total", 48, .int .u64, 8, 8⟩,
    ⟨"head", 56, .typedef "gz_headerp" (.ptr (.typedef "gz_header" (.structTy "gz_header_s"))), 8, 8⟩,
    ⟨"reqbits", 64, .int .u32, 4, 4⟩,
    ⟨"wbits", 68, .int .u32, 4, 4⟩,
    ⟨"wsize", 72, .int .u32, 4, 4⟩,
    ⟨"whave", 76, .int .u32, 4, 4⟩,
    ⟨"wnext", 80, .int .u32, 4, 4⟩,
    ⟨"window", 88, .ptr (.int .u8), 8, 8⟩,
    ⟨"hold", 96, .int .u64, 8, 8⟩,
    ⟨"bits", 104, .int .u32, 4, 4⟩,
    ⟨"length", 108, .int .u32, 4, 4⟩,
    ⟨"offset", 112, .int .u32, 4, 4⟩,
    ⟨"extra", 116, .int .u32, 4, 4⟩,
    ⟨"lencode", 120, .ptr codeConstTy, 8, 8⟩,
    ⟨"distcode", 128, .ptr codeConstTy, 8, 8⟩,
    ⟨"lenbits", 136, .int .u32, 4, 4⟩,
    ⟨"distbits", 140, .int .u32, 4, 4⟩,
    ⟨"ncode", 144, .int .u32, 4, 4⟩,
    ⟨"nlen", 148, .int .u32, 4, 4⟩,
    ⟨"ndist", 152, .int .u32, 4, 4⟩,
    ⟨"have", 156, .int .u32, 4, 4⟩,
    ⟨"next", 160, .ptr codeCTy, 8, 8⟩,
    ⟨"lens", 168, .array (.int .u16) (some 320), 640, 2⟩,
    ⟨"work", 808, .array (.int .u16) (some 288), 576, 2⟩,
    ⟨"codes", 1384, .array codeCTy (some 1732), 6928, 2⟩,
    ⟨"sane", 8312, .int .i32, 4, 4⟩,
    ⟨"back", 8316, .int .i32, 4, 4⟩,
    ⟨"was", 8320, .int .u32, 4, 4⟩
  ]

def internalStateSchema : StructSchema where
  ty := .structTy "internal_state"
  size := 5968
  align := 8
  fields := [
    ⟨"strm", 0, .typedef "z_streamp" (.ptr (.typedef "z_stream" (.structTy "z_stream_s"))), 8, 8⟩,
    ⟨"status", 8, .int .i32, 4, 4⟩,
    ⟨"pending_buf", 16, .ptr (.typedef "Bytef" (.typedef "Byte" (.int .u8))), 8, 8⟩,
    ⟨"pending_buf_size", 24, .typedef "ulg" (.int .u64), 8, 8⟩,
    ⟨"pending_out", 32, .ptr (.typedef "Bytef" (.typedef "Byte" (.int .u8))), 8, 8⟩,
    ⟨"pending", 40, .typedef "ulg" (.int .u64), 8, 8⟩,
    ⟨"wrap", 48, .int .i32, 4, 4⟩,
    ⟨"gzhead", 56, .typedef "gz_headerp" (.ptr (.typedef "gz_header" (.structTy "gz_header_s"))), 8, 8⟩,
    ⟨"gzindex", 64, .typedef "ulg" (.int .u64), 8, 8⟩,
    ⟨"method", 72, .typedef "Byte" (.int .u8), 1, 1⟩,
    ⟨"last_flush", 76, .int .i32, 4, 4⟩,
    ⟨"w_size", 80, .typedef "uInt" (.int .u32), 4, 4⟩,
    ⟨"w_bits", 84, .typedef "uInt" (.int .u32), 4, 4⟩,
    ⟨"w_mask", 88, .typedef "uInt" (.int .u32), 4, 4⟩,
    ⟨"window", 96, .ptr (.typedef "Bytef" (.typedef "Byte" (.int .u8))), 8, 8⟩,
    ⟨"window_size", 104, .typedef "ulg" (.int .u64), 8, 8⟩,
    ⟨"prev", 112, .ptr (.typedef "Posf" (.typedef "Pos" (.typedef "ush" (.int .u16)))), 8, 8⟩,
    ⟨"head", 120, .ptr (.typedef "Posf" (.typedef "Pos" (.typedef "ush" (.int .u16)))), 8, 8⟩,
    ⟨"ins_h", 128, .typedef "uInt" (.int .u32), 4, 4⟩,
    ⟨"hash_size", 132, .typedef "uInt" (.int .u32), 4, 4⟩,
    ⟨"hash_bits", 136, .typedef "uInt" (.int .u32), 4, 4⟩,
    ⟨"hash_mask", 140, .typedef "uInt" (.int .u32), 4, 4⟩,
    ⟨"hash_shift", 144, .typedef "uInt" (.int .u32), 4, 4⟩,
    ⟨"block_start", 152, .int .i64, 8, 8⟩,
    ⟨"match_length", 160, .typedef "uInt" (.int .u32), 4, 4⟩,
    ⟨"prev_match", 164, .typedef "IPos" (.int .u32), 4, 4⟩,
    ⟨"match_available", 168, .int .i32, 4, 4⟩,
    ⟨"strstart", 172, .typedef "uInt" (.int .u32), 4, 4⟩,
    ⟨"match_start", 176, .typedef "uInt" (.int .u32), 4, 4⟩,
    ⟨"lookahead", 180, .typedef "uInt" (.int .u32), 4, 4⟩,
    ⟨"prev_length", 184, .typedef "uInt" (.int .u32), 4, 4⟩,
    ⟨"max_chain_length", 188, .typedef "uInt" (.int .u32), 4, 4⟩,
    ⟨"max_lazy_match", 192, .typedef "uInt" (.int .u32), 4, 4⟩,
    ⟨"level", 196, .int .i32, 4, 4⟩,
    ⟨"strategy", 200, .int .i32, 4, 4⟩,
    ⟨"good_match", 204, .typedef "uInt" (.int .u32), 4, 4⟩,
    ⟨"nice_match", 208, .int .i32, 4, 4⟩,
    ⟨"dyn_ltree", 212, .array (.structTy "ct_data_s") (some 573), 2292, 2⟩,
    ⟨"dyn_dtree", 2504, .array (.structTy "ct_data_s") (some 61), 244, 2⟩,
    ⟨"bl_tree", 2748, .array (.structTy "ct_data_s") (some 39), 156, 2⟩,
    ⟨"l_desc", 2904, .structTy "tree_desc_s", 24, 8⟩,
    ⟨"d_desc", 2928, .structTy "tree_desc_s", 24, 8⟩,
    ⟨"bl_desc", 2952, .structTy "tree_desc_s", 24, 8⟩,
    ⟨"bl_count", 2976, .array (.typedef "ush" (.int .u16)) (some 16), 32, 2⟩,
    ⟨"heap", 3008, .array (.int .i32) (some 573), 2292, 4⟩,
    ⟨"heap_len", 5300, .int .i32, 4, 4⟩,
    ⟨"heap_max", 5304, .int .i32, 4, 4⟩,
    ⟨"depth", 5308, .array (.typedef "uch" (.int .u8)) (some 573), 573, 1⟩,
    ⟨"sym_buf", 5888, .ptr (.typedef "uchf" (.typedef "uch" (.int .u8))), 8, 8⟩,
    ⟨"lit_bufsize", 5896, .typedef "uInt" (.int .u32), 4, 4⟩,
    ⟨"sym_next", 5900, .typedef "uInt" (.int .u32), 4, 4⟩,
    ⟨"sym_end", 5904, .typedef "uInt" (.int .u32), 4, 4⟩,
    ⟨"opt_len", 5912, .typedef "ulg" (.int .u64), 8, 8⟩,
    ⟨"static_len", 5920, .typedef "ulg" (.int .u64), 8, 8⟩,
    ⟨"matches", 5928, .typedef "uInt" (.int .u32), 4, 4⟩,
    ⟨"insert", 5932, .typedef "uInt" (.int .u32), 4, 4⟩,
    ⟨"bi_buf", 5936, .typedef "ush" (.int .u16), 2, 2⟩,
    ⟨"bi_valid", 5940, .int .i32, 4, 4⟩,
    ⟨"bi_used", 5944, .int .i32, 4, 4⟩,
    ⟨"high_water", 5952, .typedef "ulg" (.int .u64), 8, 8⟩,
    ⟨"slid", 5960, .int .i32, 4, 4⟩
  ]

def gzStateSchema : StructSchema where
  ty := .structTy "gz_state"
  size := 248
  align := 8
  fields := [
    ⟨"x", 0, .structTy "gzFile_s", 24, 8⟩,
    ⟨"mode", 24, .int .i32, 4, 4⟩,
    ⟨"fd", 28, .int .i32, 4, 4⟩,
    ⟨"path", 32, .ptr (.int .i8), 8, 8⟩,
    ⟨"size", 40, .int .u32, 4, 4⟩,
    ⟨"want", 44, .int .u32, 4, 4⟩,
    ⟨"in", 48, .ptr (.int .u8), 8, 8⟩,
    ⟨"out", 56, .ptr (.int .u8), 8, 8⟩,
    ⟨"direct", 64, .int .i32, 4, 4⟩,
    ⟨"junk", 68, .int .i32, 4, 4⟩,
    ⟨"how", 72, .int .i32, 4, 4⟩,
    ⟨"again", 76, .int .i32, 4, 4⟩,
    ⟨"start", 80, .typedef "z_off64_t" (.int .i64), 8, 8⟩,
    ⟨"eof", 88, .int .i32, 4, 4⟩,
    ⟨"past", 92, .int .i32, 4, 4⟩,
    ⟨"level", 96, .int .i32, 4, 4⟩,
    ⟨"strategy", 100, .int .i32, 4, 4⟩,
    ⟨"reset", 104, .int .i32, 4, 4⟩,
    ⟨"skip", 112, .typedef "z_off64_t" (.int .i64), 8, 8⟩,
    ⟨"err", 120, .int .i32, 4, 4⟩,
    ⟨"msg", 128, .ptr (.int .i8), 8, 8⟩,
    ⟨"strm", 136, .typedef "z_stream" (.structTy "z_stream_s"), 112, 8⟩
  ]

/-! ## 2. Verified `StructLayoutOK` Certificates -/

theorem zStreamLayoutOK :
    StructLayoutOK (progOfTUs Zlib.allFiles).tags zStreamSchema where
  sizeEq := sizeofTy_z_stream_s
  alignEq := alignofTy_z_stream_s
  alignPos := by decide
  namesNodup := nodup_of_fieldsAllDistinct (by decide)
  disjointSorted := by decide
  arithOK := by decide
  fieldLayoutSome := by
    refine forall_mem_cons fieldLayout_z_stream_s_next_in
      (forall_mem_cons fieldLayout_z_stream_s_avail_in
      (forall_mem_cons fieldLayout_z_stream_s_total_in
      (forall_mem_cons fieldLayout_z_stream_s_next_out
      (forall_mem_cons fieldLayout_z_stream_s_avail_out
      (forall_mem_cons fieldLayout_z_stream_s_total_out
      (forall_mem_cons fieldLayout_z_stream_s_msg
      (forall_mem_cons fieldLayout_z_stream_s_state
      (forall_mem_cons fieldLayout_z_stream_s_zalloc
      (forall_mem_cons fieldLayout_z_stream_s_zfree
      (forall_mem_cons fieldLayout_z_stream_s_opaque
      (forall_mem_cons fieldLayout_z_stream_s_data_type
      (forall_mem_cons fieldLayout_z_stream_s_adler
      (forall_mem_cons fieldLayout_z_stream_s_reserved forall_mem_nil)))))))))))))
  fieldSizesAligns := by
    intro f hf
    simp only [zStreamSchema, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [IntKind.bytes, IntKind.align, IntKind.bits]

theorem gzHeaderLayoutOK :
    StructLayoutOK (progOfTUs Zlib.allFiles).tags gzHeaderSchema where
  sizeEq := sizeofTy_gz_header_s
  alignEq := alignofTy_gz_header_s
  alignPos := by decide
  namesNodup := nodup_of_fieldsAllDistinct (by decide)
  disjointSorted := by decide
  arithOK := by decide
  fieldLayoutSome := by
    intro f hf
    simp only [gzHeaderSchema, List.mem_cons, List.not_mem_nil, or_false] at hf ⊢
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (rw [fieldLayout_gz_header_s_eq]; rfl)
  fieldSizesAligns := by
    intro f hf
    simp only [gzHeaderSchema, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [IntKind.bytes, IntKind.align, IntKind.bits]

theorem codeLayoutOK :
    StructLayoutOK (progOfTUs Zlib.allFiles).tags codeSchema where
  sizeEq := sizeofTy_code
  alignEq := alignofTy_code
  alignPos := by decide
  namesNodup := nodup_of_fieldsAllDistinct (by decide)
  disjointSorted := by decide
  arithOK := by decide
  fieldLayoutSome := by
    intro f hf
    simp only [codeSchema, List.mem_cons, List.not_mem_nil, or_false] at hf ⊢
    rcases hf with rfl | rfl | rfl <;> (rw [fieldLayout_code_eq]; rfl)
  fieldSizesAligns := by
    intro f hf
    simp only [codeSchema, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl <;> simp [IntKind.bytes, IntKind.align, IntKind.bits]

/-- Verified `StructLayoutOK` certificate for `codeCTySchema` (`codeCTy` typedef).
Pass `codeCTyLayoutOK` (not `codeLayoutOK`) to `ArraySlice.elemStructAt` on `inflateState_codes_slice`. -/
theorem codeCTyLayoutOK :
    StructLayoutOK (progOfTUs Zlib.allFiles).tags codeCTySchema where
  sizeEq := sizeofTy_codeCTy _
  alignEq := alignofTy_codeCTy _
  alignPos := by decide
  namesNodup := nodup_of_fieldsAllDistinct (by decide)
  disjointSorted := by decide
  arithOK := by decide
  fieldLayoutSome := by
    intro f hf
    simp only [codeCTySchema, codeSchema, List.mem_cons, List.not_mem_nil, or_false] at hf ⊢
    rcases hf with rfl | rfl | rfl <;> (rw [fieldLayout_codeCTy_eq]; rfl)
  fieldSizesAligns := by
    intro f hf
    simp only [codeCTySchema, codeSchema, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl <;> simp [IntKind.bytes, IntKind.align, IntKind.bits]

theorem ctDataLayoutOK :
    StructLayoutOK (progOfTUs Zlib.allFiles).tags ctDataSchema where
  sizeEq := sizeofTy_ct_data_s
  alignEq := alignofTy_ct_data_s
  alignPos := by decide
  namesNodup := nodup_of_fieldsAllDistinct (by decide)
  disjointSorted := by decide
  arithOK := by decide
  fieldLayoutSome := by
    intro f hf
    simp only [ctDataSchema, List.mem_cons, List.not_mem_nil, or_false] at hf ⊢
    rcases hf with rfl | rfl <;> (rw [fieldLayout_ct_data_s_eq]; rfl)
  fieldSizesAligns := by
    intro f hf
    simp only [ctDataSchema, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl <;> simp

theorem staticTreeDescLayoutOK :
    StructLayoutOK (progOfTUs Zlib.allFiles).tags staticTreeDescSchema where
  sizeEq := sizeofTy_static_tree_desc_s
  alignEq := alignofTy_static_tree_desc_s
  alignPos := by decide
  namesNodup := nodup_of_fieldsAllDistinct (by decide)
  disjointSorted := by decide
  arithOK := by decide
  fieldLayoutSome := by
    intro f hf
    simp only [staticTreeDescSchema, List.mem_cons, List.not_mem_nil, or_false] at hf ⊢
    rcases hf with rfl | rfl | rfl | rfl | rfl <;> (rw [fieldLayout_static_tree_desc_s_eq]; rfl)
  fieldSizesAligns := by
    intro f hf
    simp only [staticTreeDescSchema, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl <;> simp [IntKind.bytes, IntKind.align, IntKind.bits]

theorem treeDescLayoutOK :
    StructLayoutOK (progOfTUs Zlib.allFiles).tags treeDescSchema where
  sizeEq := sizeofTy_tree_desc_s
  alignEq := alignofTy_tree_desc_s
  alignPos := by decide
  namesNodup := nodup_of_fieldsAllDistinct (by decide)
  disjointSorted := by decide
  arithOK := by decide
  fieldLayoutSome := by
    intro f hf
    simp only [treeDescSchema, List.mem_cons, List.not_mem_nil, or_false] at hf ⊢
    rcases hf with rfl | rfl | rfl <;> (rw [fieldLayout_tree_desc_s_eq]; rfl)
  fieldSizesAligns := by
    intro f hf
    simp only [treeDescSchema, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl <;> simp [IntKind.bytes, IntKind.align, IntKind.bits]

theorem configLayoutOK :
    StructLayoutOK (progOfTUs Zlib.allFiles).tags configSchema where
  sizeEq := sizeofTy_config_s
  alignEq := alignofTy_config_s
  alignPos := by decide
  namesNodup := nodup_of_fieldsAllDistinct (by decide)
  disjointSorted := by decide
  arithOK := by decide
  fieldLayoutSome := by
    intro f hf
    simp only [configSchema, List.mem_cons, List.not_mem_nil, or_false] at hf ⊢
    rcases hf with rfl | rfl | rfl | rfl | rfl <;> (rw [fieldLayout_config_s_eq]; rfl)
  fieldSizesAligns := by
    intro f hf
    simp only [configSchema, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl <;> simp [IntKind.bytes, IntKind.align, IntKind.bits]

theorem gzFileLayoutOK :
    StructLayoutOK (progOfTUs Zlib.allFiles).tags gzFileSchema where
  sizeEq := sizeofTy_gzFile_s
  alignEq := alignofTy_gzFile_s
  alignPos := by decide
  namesNodup := nodup_of_fieldsAllDistinct (by decide)
  disjointSorted := by decide
  arithOK := by decide
  fieldLayoutSome := by
    intro f hf
    simp only [gzFileSchema, List.mem_cons, List.not_mem_nil, or_false] at hf ⊢
    rcases hf with rfl | rfl | rfl <;> (rw [fieldLayout_gzFile_s_eq]; rfl)
  fieldSizesAligns := by
    intro f hf
    simp only [gzFileSchema, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl <;> simp [IntKind.bytes, IntKind.align, IntKind.bits]

private theorem inflateState_fieldLayoutSome :
    ∀ f ∈ inflateStateSchema.fields,
      fieldLayout? (progOfTUs Zlib.allFiles).tags inflateStateSchema.ty f.name = some (f.off, f.ty) := by
  intro f hf
  simp only [inflateStateSchema] at hf ⊢
  rcases List.mem_cons.mp hf with rfl | hf; · rw [fieldLayout_inflate_state_eq]; rfl
  rcases List.mem_cons.mp hf with rfl | hf; · rw [fieldLayout_inflate_state_eq]; rfl
  rcases List.mem_cons.mp hf with rfl | hf; · rw [fieldLayout_inflate_state_eq]; rfl
  rcases List.mem_cons.mp hf with rfl | hf; · rw [fieldLayout_inflate_state_eq]; rfl
  rcases List.mem_cons.mp hf with rfl | hf; · rw [fieldLayout_inflate_state_eq]; rfl
  rcases List.mem_cons.mp hf with rfl | hf; · rw [fieldLayout_inflate_state_eq]; rfl
  rcases List.mem_cons.mp hf with rfl | hf; · rw [fieldLayout_inflate_state_eq]; rfl
  rcases List.mem_cons.mp hf with rfl | hf; · rw [fieldLayout_inflate_state_eq]; rfl
  rcases List.mem_cons.mp hf with rfl | hf; · rw [fieldLayout_inflate_state_eq]; rfl
  rcases List.mem_cons.mp hf with rfl | hf; · rw [fieldLayout_inflate_state_eq]; rfl
  rcases List.mem_cons.mp hf with rfl | hf; · rw [fieldLayout_inflate_state_eq]; rfl
  rcases List.mem_cons.mp hf with rfl | hf; · rw [fieldLayout_inflate_state_eq]; rfl
  rcases List.mem_cons.mp hf with rfl | hf; · rw [fieldLayout_inflate_state_eq]; rfl
  rcases List.mem_cons.mp hf with rfl | hf; · rw [fieldLayout_inflate_state_eq]; rfl
  rcases List.mem_cons.mp hf with rfl | hf; · rw [fieldLayout_inflate_state_eq]; rfl
  rcases List.mem_cons.mp hf with rfl | hf; · rw [fieldLayout_inflate_state_eq]; rfl
  rcases List.mem_cons.mp hf with rfl | hf; · rw [fieldLayout_inflate_state_eq]; rfl
  rcases List.mem_cons.mp hf with rfl | hf; · rw [fieldLayout_inflate_state_eq]; rfl
  rcases List.mem_cons.mp hf with rfl | hf; · rw [fieldLayout_inflate_state_eq]; rfl
  rcases List.mem_cons.mp hf with rfl | hf; · rw [fieldLayout_inflate_state_eq]; rfl
  rcases List.mem_cons.mp hf with rfl | hf; · rw [fieldLayout_inflate_state_eq]; rfl
  rcases List.mem_cons.mp hf with rfl | hf; · rw [fieldLayout_inflate_state_eq]; rfl
  rcases List.mem_cons.mp hf with rfl | hf; · rw [fieldLayout_inflate_state_eq]; rfl
  rcases List.mem_cons.mp hf with rfl | hf; · rw [fieldLayout_inflate_state_eq]; rfl
  rcases List.mem_cons.mp hf with rfl | hf; · rw [fieldLayout_inflate_state_eq]; rfl
  rcases List.mem_cons.mp hf with rfl | hf; · rw [fieldLayout_inflate_state_eq]; rfl
  rcases List.mem_cons.mp hf with rfl | hf; · rw [fieldLayout_inflate_state_eq]; rfl
  rcases List.mem_cons.mp hf with rfl | hf; · rw [fieldLayout_inflate_state_eq]; rfl
  rcases List.mem_cons.mp hf with rfl | hf; · rw [fieldLayout_inflate_state_eq]; rfl
  rcases List.mem_cons.mp hf with rfl | hf; · rw [fieldLayout_inflate_state_eq]; rfl
  rcases List.mem_cons.mp hf with rfl | hf; · rw [fieldLayout_inflate_state_eq]; rfl
  rcases List.mem_cons.mp hf with rfl | hf; · rw [fieldLayout_inflate_state_eq]; rfl
  rcases List.mem_cons.mp hf with rfl | hf; · rw [fieldLayout_inflate_state_eq]; rfl
  rcases List.mem_cons.mp hf with rfl | hf; · rw [fieldLayout_inflate_state_eq]; rfl
  rcases List.mem_cons.mp hf with rfl | hf; · rw [fieldLayout_inflate_state_eq]; rfl
  rcases List.mem_cons.mp hf with rfl | hf; · rw [fieldLayout_inflate_state_eq]; rfl
  rcases List.mem_cons.mp hf with rfl | hf; · rw [fieldLayout_inflate_state_eq]; rfl
  cases hf

private theorem inflateState_fieldSizesAligns :
    ∀ f ∈ inflateStateSchema.fields,
      sizeofTy (progOfTUs Zlib.allFiles).tags f.ty = f.sz ∧
      alignofTy (progOfTUs Zlib.allFiles).tags f.ty = f.align := by
  intro f hf
  simp only [inflateStateSchema] at hf
  repeat (rcases List.mem_cons.mp hf with rfl | hf; · simp [IntKind.bytes, IntKind.align, IntKind.bits])
  cases hf

theorem inflateStateLayoutOK :
    StructLayoutOK (progOfTUs Zlib.allFiles).tags inflateStateSchema where
  sizeEq := sizeofTy_inflate_state
  alignEq := alignofTy_inflate_state
  alignPos := by decide
  namesNodup := nodup_of_fieldsAllDistinct (by decide)
  disjointSorted := by decide
  arithOK := by decide
  fieldLayoutSome := inflateState_fieldLayoutSome
  fieldSizesAligns := inflateState_fieldSizesAligns

private theorem internalState_fieldLayoutSome :
    ∀ f ∈ internalStateSchema.fields,
      fieldLayout? (progOfTUs Zlib.allFiles).tags internalStateSchema.ty f.name = some (f.off, f.ty) := by
  intro f hf
  simp only [internalStateSchema] at hf ⊢
  repeat (rcases List.mem_cons.mp hf with rfl | hf; · rw [fieldLayout_internal_state_eq]; rfl)
  cases hf

private theorem internalState_fieldSizesAligns :
    ∀ f ∈ internalStateSchema.fields,
      sizeofTy (progOfTUs Zlib.allFiles).tags f.ty = f.sz ∧
      alignofTy (progOfTUs Zlib.allFiles).tags f.ty = f.align := by
  intro f hf
  simp only [internalStateSchema] at hf
  repeat (rcases List.mem_cons.mp hf with rfl | hf; · simp [IntKind.bytes, IntKind.align, IntKind.bits,
    sizeofTy_ct_data_s, alignofTy_ct_data_s, sizeofTy_tree_desc_s, alignofTy_tree_desc_s])
  cases hf

theorem internalStateLayoutOK :
    StructLayoutOK (progOfTUs Zlib.allFiles).tags internalStateSchema where
  sizeEq := sizeofTy_internal_state
  alignEq := alignofTy_internal_state
  alignPos := by decide
  namesNodup := nodup_of_fieldsAllDistinct (by decide)
  disjointSorted := by decide
  arithOK := by decide
  fieldLayoutSome := internalState_fieldLayoutSome
  fieldSizesAligns := internalState_fieldSizesAligns

private theorem gzState_fieldLayoutSome :
    ∀ f ∈ gzStateSchema.fields,
      fieldLayout? (progOfTUs Zlib.allFiles).tags gzStateSchema.ty f.name = some (f.off, f.ty) := by
  intro f hf
  simp only [gzStateSchema] at hf ⊢
  repeat (rcases List.mem_cons.mp hf with rfl | hf; · rw [fieldLayout_gz_state_eq]; rfl)
  cases hf

private theorem gzState_fieldSizesAligns :
    ∀ f ∈ gzStateSchema.fields,
      sizeofTy (progOfTUs Zlib.allFiles).tags f.ty = f.sz ∧
      alignofTy (progOfTUs Zlib.allFiles).tags f.ty = f.align := by
  intro f hf
  simp only [gzStateSchema] at hf
  repeat (rcases List.mem_cons.mp hf with rfl | hf; · simp [IntKind.bytes, IntKind.align, IntKind.bits,
    sizeofTy_gzFile_s, alignofTy_gzFile_s, sizeofTy_z_stream_s, alignofTy_z_stream_s])
  cases hf

theorem gzStateLayoutOK :
    StructLayoutOK (progOfTUs Zlib.allFiles).tags gzStateSchema where
  sizeEq := sizeofTy_gz_state
  alignEq := alignofTy_gz_state
  alignPos := by decide
  namesNodup := nodup_of_fieldsAllDistinct (by decide)
  disjointSorted := by decide
  arithOK := by decide
  fieldLayoutSome := gzState_fieldLayoutSome
  fieldSizesAligns := gzState_fieldSizesAligns

/-! ## 3. `InitLibzProps` / `InitLibzAllProps` Wrappers -/

theorem zStreamLayoutOK_of_props {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzProps prog gEnv m0 os0) : StructLayoutOK prog.tags zStreamSchema :=
  h.prog_tags_eq ▸ zStreamLayoutOK

theorem gzHeaderLayoutOK_of_props {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzProps prog gEnv m0 os0) : StructLayoutOK prog.tags gzHeaderSchema :=
  h.prog_tags_eq ▸ gzHeaderLayoutOK

theorem codeLayoutOK_of_props {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzProps prog gEnv m0 os0) : StructLayoutOK prog.tags codeSchema :=
  h.prog_tags_eq ▸ codeLayoutOK

theorem codeCTyLayoutOK_of_props {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzProps prog gEnv m0 os0) : StructLayoutOK prog.tags codeCTySchema :=
  h.prog_tags_eq ▸ codeCTyLayoutOK

theorem ctDataLayoutOK_of_props {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzProps prog gEnv m0 os0) : StructLayoutOK prog.tags ctDataSchema :=
  h.prog_tags_eq ▸ ctDataLayoutOK

theorem staticTreeDescLayoutOK_of_props {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzProps prog gEnv m0 os0) : StructLayoutOK prog.tags staticTreeDescSchema :=
  h.prog_tags_eq ▸ staticTreeDescLayoutOK

theorem treeDescLayoutOK_of_props {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzProps prog gEnv m0 os0) : StructLayoutOK prog.tags treeDescSchema :=
  h.prog_tags_eq ▸ treeDescLayoutOK

theorem configLayoutOK_of_props {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzProps prog gEnv m0 os0) : StructLayoutOK prog.tags configSchema :=
  h.prog_tags_eq ▸ configLayoutOK

theorem gzFileLayoutOK_of_props {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzProps prog gEnv m0 os0) : StructLayoutOK prog.tags gzFileSchema :=
  h.prog_tags_eq ▸ gzFileLayoutOK

theorem inflateStateLayoutOK_of_props {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzProps prog gEnv m0 os0) : StructLayoutOK prog.tags inflateStateSchema :=
  h.prog_tags_eq ▸ inflateStateLayoutOK

theorem internalStateLayoutOK_of_props {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzProps prog gEnv m0 os0) : StructLayoutOK prog.tags internalStateSchema :=
  h.prog_tags_eq ▸ internalStateLayoutOK

theorem gzStateLayoutOK_of_props {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzProps prog gEnv m0 os0) : StructLayoutOK prog.tags gzStateSchema :=
  h.prog_tags_eq ▸ gzStateLayoutOK

theorem zStreamLayoutOK_of_init {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) : StructLayoutOK prog.tags zStreamSchema :=
  zStreamLayoutOK_of_props h.base

theorem gzHeaderLayoutOK_of_init {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) : StructLayoutOK prog.tags gzHeaderSchema :=
  gzHeaderLayoutOK_of_props h.base

theorem codeLayoutOK_of_init {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) : StructLayoutOK prog.tags codeSchema :=
  codeLayoutOK_of_props h.base

theorem codeCTyLayoutOK_of_init {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) : StructLayoutOK prog.tags codeCTySchema :=
  codeCTyLayoutOK_of_props h.base

theorem ctDataLayoutOK_of_init {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) : StructLayoutOK prog.tags ctDataSchema :=
  ctDataLayoutOK_of_props h.base

theorem staticTreeDescLayoutOK_of_init {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) : StructLayoutOK prog.tags staticTreeDescSchema :=
  staticTreeDescLayoutOK_of_props h.base

theorem treeDescLayoutOK_of_init {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) : StructLayoutOK prog.tags treeDescSchema :=
  treeDescLayoutOK_of_props h.base

theorem configLayoutOK_of_init {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) : StructLayoutOK prog.tags configSchema :=
  configLayoutOK_of_props h.base

theorem gzFileLayoutOK_of_init {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) : StructLayoutOK prog.tags gzFileSchema :=
  gzFileLayoutOK_of_props h.base

theorem inflateStateLayoutOK_of_init {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) : StructLayoutOK prog.tags inflateStateSchema :=
  inflateStateLayoutOK_of_props h.base

theorem internalStateLayoutOK_of_init {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) : StructLayoutOK prog.tags internalStateSchema :=
  internalStateLayoutOK_of_props h.base

theorem gzStateLayoutOK_of_init {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) : StructLayoutOK prog.tags gzStateSchema :=
  gzStateLayoutOK_of_props h.base

/-! ## 4. Array-Slice & Embedded-Member Convenience Lemmas -/

theorem inflateState_lens_slice {tags : TypeEnv} {m : Mem} {b : BlockId} {off : Int64}
    {reqRW : Bool} {vals : FieldVals}
    (hs : StructAt tags m b off inflateStateSchema reqRW vals) :
    ArraySlice tags m b (Int64.ofInt (off.toInt + 168)) (.int .u16) 320 reqRW :=
  hs.arrayField (fld := "lens") (fd := ⟨"lens", 168, .array (.int .u16) (some 320), 640, 2⟩)
    rfl rfl (by simp only [sizeofTy_int]; decide) (by simp only [alignofTy_int]; decide)
    (by simp only [sizeofTy_int, alignofTy_int]; decide)

theorem inflateState_work_slice {tags : TypeEnv} {m : Mem} {b : BlockId} {off : Int64}
    {reqRW : Bool} {vals : FieldVals}
    (hs : StructAt tags m b off inflateStateSchema reqRW vals) :
    ArraySlice tags m b (Int64.ofInt (off.toInt + 808)) (.int .u16) 288 reqRW :=
  hs.arrayField (fld := "work") (fd := ⟨"work", 808, .array (.int .u16) (some 288), 576, 2⟩)
    rfl rfl (by simp only [sizeofTy_int]; decide) (by simp only [alignofTy_int]; decide)
    (by simp only [sizeofTy_int, alignofTy_int]; decide)

/-- `ArraySlice` view of `inflate_state.codes[0..1732)` (element type `codeCTy`).
Use `ArraySlice.elemStructAt hslice codeCTyLayoutOK rfl hi` (with `codeCTySchema`, not `codeSchema`)
to obtain a `StructAt` view of any element `codes[i]`. -/
theorem inflateState_codes_slice {tags : TypeEnv} {m : Mem} {b : BlockId} {off : Int64}
    {reqRW : Bool} {vals : FieldVals}
    (hs : StructAt tags m b off inflateStateSchema reqRW vals) :
    ArraySlice tags m b (Int64.ofInt (off.toInt + 1384)) codeCTy 1732 reqRW :=
  hs.arrayField (fld := "codes") (fd := ⟨"codes", 1384, .array codeCTy (some 1732), 6928, 2⟩)
    rfl rfl (by simp) (by simp) (by simp)

theorem internalState_dyn_ltree_slice {m : Mem} {b : BlockId} {off : Int64}
    {reqRW : Bool} {vals : FieldVals}
    (hs : StructAt (progOfTUs Zlib.allFiles).tags m b off internalStateSchema reqRW vals) :
    ArraySlice (progOfTUs Zlib.allFiles).tags m b (Int64.ofInt (off.toInt + 212))
      (.structTy "ct_data_s") 573 reqRW :=
  hs.arrayField (fld := "dyn_ltree")
    (fd := ⟨"dyn_ltree", 212, .array (.structTy "ct_data_s") (some 573), 2292, 2⟩)
    rfl rfl (by rw [sizeofTy_ct_data_s]; decide) (by rw [alignofTy_ct_data_s]; decide)
    (by rw [sizeofTy_ct_data_s, alignofTy_ct_data_s]; decide)

theorem internalState_dyn_dtree_slice {m : Mem} {b : BlockId} {off : Int64}
    {reqRW : Bool} {vals : FieldVals}
    (hs : StructAt (progOfTUs Zlib.allFiles).tags m b off internalStateSchema reqRW vals) :
    ArraySlice (progOfTUs Zlib.allFiles).tags m b (Int64.ofInt (off.toInt + 2504))
      (.structTy "ct_data_s") 61 reqRW :=
  hs.arrayField (fld := "dyn_dtree")
    (fd := ⟨"dyn_dtree", 2504, .array (.structTy "ct_data_s") (some 61), 244, 2⟩)
    rfl rfl (by rw [sizeofTy_ct_data_s]; decide) (by rw [alignofTy_ct_data_s]; decide)
    (by rw [sizeofTy_ct_data_s, alignofTy_ct_data_s]; decide)

theorem internalState_bl_tree_slice {m : Mem} {b : BlockId} {off : Int64}
    {reqRW : Bool} {vals : FieldVals}
    (hs : StructAt (progOfTUs Zlib.allFiles).tags m b off internalStateSchema reqRW vals) :
    ArraySlice (progOfTUs Zlib.allFiles).tags m b (Int64.ofInt (off.toInt + 2748))
      (.structTy "ct_data_s") 39 reqRW :=
  hs.arrayField (fld := "bl_tree")
    (fd := ⟨"bl_tree", 2748, .array (.structTy "ct_data_s") (some 39), 156, 2⟩)
    rfl rfl (by rw [sizeofTy_ct_data_s]; decide) (by rw [alignofTy_ct_data_s]; decide)
    (by rw [sizeofTy_ct_data_s, alignofTy_ct_data_s]; decide)

theorem internalState_bl_count_slice {tags : TypeEnv} {m : Mem} {b : BlockId} {off : Int64}
    {reqRW : Bool} {vals : FieldVals}
    (hs : StructAt tags m b off internalStateSchema reqRW vals) :
    ArraySlice tags m b (Int64.ofInt (off.toInt + 2976)) (.typedef "ush" (.int .u16)) 16 reqRW :=
  hs.arrayField (fld := "bl_count")
    (fd := ⟨"bl_count", 2976, .array (.typedef "ush" (.int .u16)) (some 16), 32, 2⟩)
    rfl rfl (by simp only [sizeofTy_typedef, sizeofTy_int]; decide)
    (by simp only [alignofTy_typedef, alignofTy_int]; decide)
    (by simp only [sizeofTy_typedef, sizeofTy_int, alignofTy_typedef, alignofTy_int]; decide)

theorem internalState_heap_slice {tags : TypeEnv} {m : Mem} {b : BlockId} {off : Int64}
    {reqRW : Bool} {vals : FieldVals}
    (hs : StructAt tags m b off internalStateSchema reqRW vals) :
    ArraySlice tags m b (Int64.ofInt (off.toInt + 3008)) (.int .i32) 573 reqRW :=
  hs.arrayField (fld := "heap")
    (fd := ⟨"heap", 3008, .array (.int .i32) (some 573), 2292, 4⟩)
    rfl rfl (by simp only [sizeofTy_int]; decide) (by simp only [alignofTy_int]; decide)
    (by simp only [sizeofTy_int, alignofTy_int]; decide)

theorem internalState_depth_slice {tags : TypeEnv} {m : Mem} {b : BlockId} {off : Int64}
    {reqRW : Bool} {vals : FieldVals}
    (hs : StructAt tags m b off internalStateSchema reqRW vals) :
    ArraySlice tags m b (Int64.ofInt (off.toInt + 5308)) (.typedef "uch" (.int .u8)) 573 reqRW :=
  hs.arrayField (fld := "depth")
    (fd := ⟨"depth", 5308, .array (.typedef "uch" (.int .u8)) (some 573), 573, 1⟩)
    rfl rfl (by simp only [sizeofTy_typedef, sizeofTy_int]; decide)
    (by simp only [alignofTy_typedef, alignofTy_int]; decide)
    (by simp only [sizeofTy_typedef, sizeofTy_int, alignofTy_typedef, alignofTy_int]; decide)

theorem gzState_x_member {tags : TypeEnv} {m : Mem} {b : BlockId} {off : Int64}
    {reqRW : Bool} {vals : FieldVals}
    (hs : StructAt tags m b off gzStateSchema reqRW vals)
    (hok : StructLayoutOK tags gzFileSchema) :
    StructAt tags m b (Int64.ofInt (off.toInt + 0)) gzFileSchema reqRW FieldVals.empty :=
  hs.member_empty (fld := "x") (fd := ⟨"x", 0, .structTy "gzFile_s", 24, 8⟩) rfl hok rfl

theorem gzState_strm_member {tags : TypeEnv} {m : Mem} {b : BlockId} {off : Int64}
    {reqRW : Bool} {vals : FieldVals}
    (hs : StructAt tags m b off gzStateSchema reqRW vals)
    (hok : StructLayoutOK tags zStreamSchema) :
    StructAt tags m b (Int64.ofInt (off.toInt + 136)) zStreamSchema reqRW FieldVals.empty :=
  hs.member_empty (fld := "strm")
    (fd := ⟨"strm", 136, .typedef "z_stream" (.structTy "z_stream_s"), 112, 8⟩) rfl hok rfl

theorem internalState_l_desc_member {tags : TypeEnv} {m : Mem} {b : BlockId} {off : Int64}
    {reqRW : Bool} {vals : FieldVals}
    (hs : StructAt tags m b off internalStateSchema reqRW vals)
    (hok : StructLayoutOK tags treeDescSchema) :
    StructAt tags m b (Int64.ofInt (off.toInt + 2904)) treeDescSchema reqRW FieldVals.empty :=
  hs.member_empty (fld := "l_desc") (fd := ⟨"l_desc", 2904, .structTy "tree_desc_s", 24, 8⟩)
    rfl hok rfl

theorem internalState_d_desc_member {tags : TypeEnv} {m : Mem} {b : BlockId} {off : Int64}
    {reqRW : Bool} {vals : FieldVals}
    (hs : StructAt tags m b off internalStateSchema reqRW vals)
    (hok : StructLayoutOK tags treeDescSchema) :
    StructAt tags m b (Int64.ofInt (off.toInt + 2928)) treeDescSchema reqRW FieldVals.empty :=
  hs.member_empty (fld := "d_desc") (fd := ⟨"d_desc", 2928, .structTy "tree_desc_s", 24, 8⟩)
    rfl hok rfl

theorem internalState_bl_desc_member {tags : TypeEnv} {m : Mem} {b : BlockId} {off : Int64}
    {reqRW : Bool} {vals : FieldVals}
    (hs : StructAt tags m b off internalStateSchema reqRW vals)
    (hok : StructLayoutOK tags treeDescSchema) :
    StructAt tags m b (Int64.ofInt (off.toInt + 2952)) treeDescSchema reqRW FieldVals.empty :=
  hs.member_empty (fld := "bl_desc") (fd := ⟨"bl_desc", 2952, .structTy "tree_desc_s", 24, 8⟩)
    rfl hok rfl

namespace SmokeTests

private theorem smoke_codes_slice_elem
    {m : Mem} {b : BlockId} {off : Int64} {vals : FieldVals}
    (hs : StructAt (progOfTUs Zlib.allFiles).tags m b off inflateStateSchema false vals)
    {i : Nat} (hi : i < 1732) :
    StructAt (progOfTUs Zlib.allFiles).tags m b
      (Int64.ofInt ((Int64.ofInt (off.toInt + 1384)).toInt + (i * codeCTySchema.size : Nat)))
      codeCTySchema false FieldVals.empty := by
  have hslice := inflateState_codes_slice hs
  exact hslice.elemStructAt codeCTyLayoutOK rfl hi

c_tu_begin toyLoopTU "toy_loop.c"

c_include_local "abi_common.h"

c_fn unsigned int toy_loop(z_streamp strm) {
  unsigned int n;
  do {
    n = strm->avail_in;
    if (n == 0) goto lbl_zero;
    strm->avail_in -= 1;
    lbl_step:
    n = strm->avail_in;
    continue;
    lbl_zero:
    strm->avail_out = 0;
    n = 0;
  } while (n != 0);
  return strm->avail_out;
}

c_tu_end toyLoopTU

private def toyLoopBodyAnn (Inv GStep GZero : SymState → Nat → SymState → Prop)
    (meas : SymState → Nat) : AnnStmt :=
  .block [
    .decl ⟨"n", .int .u32, false, none⟩,
    .doWhileGotos
      (.block [
        .expr (.assign .eq (.var "n") (.arrow (.var "strm") "avail_in")),
        .ifStmt (.binary .eq (.var "n") (.lit 0 .i32 .none .dec none))
          (.gotoStmt "lbl_zero") none,
        .expr (.assign .subEq (.arrow (.var "strm") "avail_in") (.lit 1 .i32 .none .dec none)),
        .labelStmt "lbl_step" .nop,
        .expr (.assign .eq (.var "n") (.arrow (.var "strm") "avail_in")),
        .continueStmt,
        .labelStmt "lbl_zero" .nop,
        .expr (.assign .eq (.arrow (.var "strm") "avail_out") (.lit 0 .i32 .none .dec none)),
        .expr (.assign .eq (.var "n") (.lit 0 .i32 .none .dec none))
      ])
      (.binary .ne (.var "n") (.lit 0 .i32 .none .dec none))
      Inv [("lbl_step", GStep), ("lbl_zero", GZero)] meas,
    .returnStmt (some (.arrow (.var "strm") "avail_out"))
  ]

private theorem toyLoopBodyAnn_erase (Inv GStep GZero meas) :
    (toyLoopBodyAnn Inv GStep GZero meas).erase = toyLoopTU_fn_toy_loop.body := rfl

private theorem smoke_toyLoop_vcFn
    (prog : Prog) (cfg : PointerConfig) (ext : ExtHandler)
    (specs : SpecEnv prog cfg ext) (htags : prog.tags = (progOfTUs Zlib.allFiles).tags) :
    let fn := toyLoopTU_fn_toy_loop
    let Inv : SymState → Nat → SymState → Prop := fun s0 n s =>
      ∃ (sb : BlockId) (vin vout : BitVec IntKind.u32.bits) (vals : FieldVals),
        s0.regs.lookup "strm" = some (.ptr sb 0, .typedef "z_streamp" (.ptr (.typedef "z_stream" (.structTy "z_stream_s")))) ∧
        s.regs.lookup "strm" = some (.ptr sb 0, .typedef "z_streamp" (.ptr (.typedef "z_stream" (.structTy "z_stream_s")))) ∧
        (∃ nv, s.regs.lookup "n" = some (nv, .int .u32) ∧
          (match nv with | .int .u32 k => k ≠ 0 | _ => True)) ∧
        s.stack = s0.stack ∧
        s.os = s0.os ∧
        n = 2 * vin.toNat + 1 ∧
        vals "avail_in" = some (.int .u32 vin) ∧
        vals "avail_out" = some (.int .u32 vout) ∧
        StructAt prog.tags s.mem sb 0 zStreamSchema true vals
    let GStep : SymState → Nat → SymState → Prop := fun s0 n s =>
      ∃ (sb : BlockId) (vin vout : BitVec IntKind.u32.bits) (vals : FieldVals),
        s0.regs.lookup "strm" = some (.ptr sb 0, .typedef "z_streamp" (.ptr (.typedef "z_stream" (.structTy "z_stream_s")))) ∧
        s.regs.lookup "strm" = some (.ptr sb 0, .typedef "z_streamp" (.ptr (.typedef "z_stream" (.structTy "z_stream_s")))) ∧
        (∃ nv, s.regs.lookup "n" = some (nv, .int .u32)) ∧
        s.stack = s0.stack ∧
        s.os = s0.os ∧
        2 * vin.toNat + 1 < n ∧
        vals "avail_in" = some (.int .u32 vin) ∧
        vals "avail_out" = some (.int .u32 vout) ∧
        StructAt prog.tags s.mem sb 0 zStreamSchema true vals
    let GZero : SymState → Nat → SymState → Prop := fun s0 n s =>
      ∃ (sb : BlockId) (vin vout : BitVec IntKind.u32.bits) (vals : FieldVals),
        s0.regs.lookup "strm" = some (.ptr sb 0, .typedef "z_streamp" (.ptr (.typedef "z_stream" (.structTy "z_stream_s")))) ∧
        s.regs.lookup "strm" = some (.ptr sb 0, .typedef "z_streamp" (.ptr (.typedef "z_stream" (.structTy "z_stream_s")))) ∧
        (∃ nv, s.regs.lookup "n" = some (nv, .int .u32)) ∧
        s.stack = s0.stack ∧
        s.os = s0.os ∧
        n = 0 ∧
        vals "avail_in" = some (.int .u32 vin) ∧
        vals "avail_out" = some (.int .u32 vout) ∧
        StructAt prog.tags s.mem sb 0 zStreamSchema true vals
    let meas : SymState → Nat := fun s =>
      match s.regs.lookup "strm" with
      | some (.ptr sb _, _) =>
        match Zlib.Spec.readNatField? prog.tags s.mem (.ptr sb 0) "z_stream_s" "avail_in" with
        | some k =>
          2 * k + (match s.regs.lookup "n" with
            | some (.int .u32 nv, _) => if nv == 0 then 0 else 1
            | _ => 1)
        | none => 0
      | _ => 0
    vcFn prog cfg specs fn (toyLoopBodyAnn Inv GStep GZero meas)
      (fun m _ args => ∃ (sb : BlockId) (vin vout : BitVec IntKind.u32.bits),
        args = [.ptr sb 0] ∧
        StructAt prog.tags m sb 0 zStreamSchema true
          ((FieldVals.empty.set "avail_in" (.int .u32 vin)).set "avail_out" (.int .u32 vout)))
      (fun _ _ _ rv _ _ => ∃ rv32 : BitVec IntKind.u32.bits, rv = .int .u32 rv32) := by
  intro fn Inv GStep GZero meas m os args hvt hlen hpre
  rcases hpre with ⟨sb, vin, vout, rfl, hs0⟩
  have hmeas_eq : ∀ (m' : Mem) (r' : RegEnv) (k' : BitVec IntKind.u32.bits)
      (nv' : Val) (vals' : FieldVals) (os' : OSState),
      r'.lookup "strm" = some (.ptr sb 0, .typedef "z_streamp" (.ptr (.typedef "z_stream" (.structTy "z_stream_s")))) →
      r'.lookup "n" = some (nv', .int .u32) →
      StructAt prog.tags m' sb 0 zStreamSchema true vals' →
      vals' "avail_in" = some (.int .u32 k') →
      meas { regs := r', stack := [], mem := m', os := os' } =
        2 * k'.toNat + (match nv' with | .int .u32 kv => if kv == 0 then 0 else 1 | _ => 1) := by
    intro m' r' k' nv' vals' os' hr' hnr' hs' hval
    have hrd := hs'.readField (fld := "avail_in")
      (fd := ⟨"avail_in", 8, .typedef "uInt" (.int .u32), 4, 4⟩)
      (by vc_schema_field_tac) hval
    have hrd' : Zlib.Spec.readNatField? prog.tags m' (.ptr sb 0) "z_stream_s" "avail_in" = some k'.toNat := by
      unfold Zlib.Spec.readNatField? Zlib.Spec.readField?
      have hfl : fieldLayout? prog.tags (.structTy "z_stream_s") "avail_in" =
          some (8, .typedef "uInt" (.int .u32)) := by
        rw [htags]; exact fieldLayout_z_stream_s_avail_in
      simp only [PtrOrigin.covers, Option.all_none, guard_true, hfl, bind, Option.bind]
      have hrd1 : Sem.readVal prog.tags m' sb (Int64.ofInt (Int64.toInt 0 + (8 : Nat)))
          (.typedef "uInt" (.int .u32)) = some (.int .u32 k') := hrd
      have hsel : Sem.readSelection prog.tags m' [] .rval [] sb (Int64.ofInt (Int64.toInt 0 + (8 : Nat)))
          (.typedef "uInt" (.int .u32)) none (some "avail_in") =
          some (.rval (.int .u32 k') (CTy.typedef "uInt" (.int .u32)).decay) := by
        change (Sem.readVal _ _ _ _ _).map _ = _
        rw [hrd1]
        rfl
      rw [hsel]; rfl
    simp only [meas, hr', hnr', hrd']
    cases nv' <;> first | rfl | (rename_i k _; cases k <;> rfl)
  have hreg_len : ∀ (r : RegEnv) (k : String) (v : Val) (ty : CTy),
      (r.set k v ty).length = r.length := by
    intro r k v ty
    induction r with
    | nil => rfl
    | cons hd tl ih =>
      rcases hd with ⟨y, ov, oty⟩
      simp only [RegEnv.set]
      split
      · rfl
      · simp [ih]
  dsimp only [fn, toyLoopBodyAnn, toyLoopTU_fn_toy_loop]
  vc_unfold_to_loop
  refine ⟨by simp only [sizeofTy_int, IntKind.bytes, ptrDiffLimit]; decide,
    by simp only [alignofTy_int, IntKind.align]; decide, ?_⟩
  refine vcStmt_doWhileGotos_two_intro (by vc_find_goto) (by vc_find_goto) ?hinit ?hstep ?hg1 ?hg2
  case hinit =>
    have hstrm0 : RegEnv.lookup
        (("n", Val.undef, CTy.int IntKind.u32) ::
          List.map (fun (x : Param × Val) => (x.fst.name, x.snd, x.fst.ty))
            ((List.zipWith Prod.mk
                  [{ name := "strm",
                     ty := CTy.typedef "z_streamp" (CTy.typedef "z_stream" (CTy.structTy "z_stream_s")).ptr }]
                  (List.take 1 [Val.ptr sb 0])).reverseAux []))
        "strm" =
        some (.ptr sb 0, .typedef "z_streamp" (.ptr (.typedef "z_stream" (.structTy "z_stream_s")))) := by
      simp only [RegEnv.lookup, List.take, List.zipWith, List.reverseAux, List.map,
        string_beq_eq_decide, String.reduceEq, decide_false, Bool.false_eq_true, ↓reduceIte, decide_true]
    have hn0 : RegEnv.lookup
        (("n", Val.undef, CTy.int IntKind.u32) ::
          List.map (fun (x : Param × Val) => (x.fst.name, x.snd, x.fst.ty))
            ((List.zipWith Prod.mk
                  [{ name := "strm",
                     ty := CTy.typedef "z_streamp" (CTy.typedef "z_stream" (CTy.structTy "z_stream_s")).ptr }]
                  (List.take 1 [Val.ptr sb 0])).reverseAux []))
        "n" = some (.undef, .int .u32) := by
      simp only [RegEnv.lookup, string_beq_eq_decide, decide_true, ↓reduceIte]
    refine ⟨sb, vin, vout, _, hstrm0, hstrm0, ⟨.undef, hn0, trivial⟩, rfl, rfl, ?_,
      by simp [FieldVals.set],
      by simp [FieldVals.set], hs0⟩
    exact hmeas_eq m _ vin .undef _ os hstrm0 hn0 hs0 (by simp)
  case hstep =>
    intro n s1 ⟨sb1, vin1, vout1, vals1, hr0, hr1, ⟨nv1, hnr1, hnv_nz⟩, hstk1, hos1, hn1, hvi1, hvo1, hs1⟩
    simp only [RegEnv.lookup, List.take, List.zipWith, List.reverseAux, List.map,
      string_beq_eq_decide, String.reduceEq, decide_false, Bool.false_eq_true, ↓reduceIte,
      decide_true, Option.some.injEq, Prod.mk.injEq] at hr0
    rcases hr0 with ⟨hpt0, _⟩
    injection hpt0 with hsb_eq
    subst sb1
    rcases s1 with ⟨r1, stk1, m1, os1⟩
    dsimp only at hstk1 hos1 hr1 hnr1 hs1
    subst hstk1; subst hos1
    vc_unfold_to_loop
    rw [hnr1]
    vc_unfold_to_loop
    vc_arrow_read
    vc_unfold_to_loop
    rw [hnr1]
    vc_unfold_to_loop
    refine ⟨⟨vin1, rfl⟩, fun bv' heq_bv => ?_⟩
    rw [heq_bv]
    vc_unfold_to_loop
    have hnr1' : (r1.set "n" (.int .u32 vin1) (.int .u32)).lookup "n" =
        some (.int .u32 vin1, .int .u32) := RegEnv.lookup_set_eq _ hnr1
    have hr1' : (r1.set "n" (.int .u32 vin1) (.int .u32)).lookup "strm" =
        some (.ptr sb 0, .typedef "z_streamp" (.ptr (.typedef "z_stream" (.structTy "z_stream_s")))) := by
      rw [RegEnv.lookup_set_ne _ _ _ (by decide)]; exact hr1
    rw [hnr1']
    vc_unfold_to_loop
    constructor
    · intro hzero
      have hvin0_nat : vin1.toNat = 0 := by
        by_cases h : vin1.toNat = 0
        · exact h
        · exfalso; apply hzero; simp [h]
      have hvin0 : vin1 = 0 := BitVec.eq_of_toNat_eq (by simpa using hvin0_nat)
      subst hvin0
      vc_unfold_to_loop
      have hgt_some : AnnStmt.findGotoAnnList "lbl_zero"
          [.expr (.assign .subEq (.arrow (.var "strm") "avail_in") (.lit 1 .i32 .none .dec none)),
           .labelStmt "lbl_step" .nop,
           .expr (.assign .eq (.var "n") (.arrow (.var "strm") "avail_in")),
           .continueStmt,
           .labelStmt "lbl_zero" .nop,
           .expr (.assign .eq (.arrow (.var "strm") "avail_out") (.lit 0 .i32 .none .dec none)),
           .expr (.assign .eq (.var "n") (.lit 0 .i32 .none .dec none))] =
          some (.nop, [.stmts [
            .expr (.assign .eq (.arrow (.var "strm") "avail_out") (.lit 0 .i32 .none .dec none)),
            .expr (.assign .eq (.var "n") (.lit 0 .i32 .none .dec none))]]) := by
        vc_find_goto
      split
      · rename_i tgt_z fs_z h_some
        rw [hgt_some] at h_some
        injection h_some with hpair
        injection hpair with htgt hfs
        subst htgt
        subst hfs
        vc_unfold_to_loop
        vc_arrow_write
        vc_unfold_to_loop
        vc_arrow_write
        refine ⟨⟨0, rfl⟩, fun m2 _ hs2 _ => ?_⟩
        vc_unfold_to_loop
        rw [hnr1']
        vc_unfold_to_loop
        rw [hnr1']
        vc_unfold_to_loop
        refine ⟨⟨0, rfl⟩, fun bv' heq_bv => ?_⟩
        rw [heq_bv]
        vc_unfold_to_loop
        have hnr_z : ((r1.set "n" (.int .u32 0) (.int .u32)).set "n" (.int .u32 0) (.int .u32)).lookup "n" =
            some (.int .u32 0, .int .u32) := RegEnv.lookup_set_eq _ hnr1'
        simp only [hreg_len, Nat.sub_self, List.drop_zero, List.map_nil]
        rw [hnr_z]
        vc_unfold_to_loop
        constructor
        · intro hne
          exfalso; apply hne; decide
        · intro _
          vc_unfold_to_loop
          vc_arrow_read
          vc_unfold_to_loop
          exact ⟨0, rfl⟩
      · rename_i h_none
        rw [hgt_some] at h_none
        cases h_none
    · intro hnz
      have hvin_pos : 0 < vin1.toNat := by
        have hzero_nat : ¬ (vin1.toNat = 0) := by
          intro heq
          apply hnz
          simp [heq]
          decide
        omega
      vc_unfold_to_loop
      vc_arrow_write
      vc_unfold_to_loop
      vc_arrow_write
      vc_unfold_to_loop
      have h1_eq : BitVec.ofInt IntKind.u32.bits (BitVec.ofInt IntKind.i32.bits 1).toInt =
          (1 : BitVec IntKind.u32.bits) := by decide
      rw [h1_eq]
      refine ⟨⟨vin1 - 1, rfl⟩, fun m2 _ hs2 _ => ?_⟩
      vc_unfold_to_loop
      rw [hnr1']
      vc_unfold_to_loop
      vc_arrow_read
      vc_unfold_to_loop
      rw [hnr1']
      vc_unfold_to_loop
      refine ⟨⟨vin1 - 1, rfl⟩, fun bv2 heq_bv2 => ?_⟩
      rw [heq_bv2]
      vc_unfold_to_loop
      have hnr2 : ((r1.set "n" (.int .u32 vin1) (.int .u32)).set "n"
          (.int .u32 (vin1 - 1)) (.int .u32)).lookup "n" =
          some (.int .u32 (vin1 - 1), .int .u32) := RegEnv.lookup_set_eq _ hnr1'
      have hr2 : ((r1.set "n" (.int .u32 vin1) (.int .u32)).set "n"
          (.int .u32 (vin1 - 1)) (.int .u32)).lookup "strm" =
          some (.ptr sb 0, .typedef "z_streamp" (.ptr (.typedef "z_stream" (.structTy "z_stream_s")))) := by
        rw [RegEnv.lookup_set_ne _ _ _ (by decide)]; exact hr1'
      have hhr_len2 := hreg_len (r1.set "n" (.int .u32 vin1) (.int .u32)) "n"
        (.int .u32 (vin1 - 1)) (.int .u32)
      have hhr_len1 := hreg_len r1 "n" (.int .u32 vin1) (.int .u32)
      simp only [hhr_len2, hhr_len1, Nat.sub_self, List.drop_zero, List.map_nil]
      rw [hnr2]
      vc_unfold_to_loop
      constructor
      · intro hne
        have hv1_ne0 : vin1 - 1 ≠ 0 := by
          intro h_eq
          apply hne
          rw [h_eq]
          decide
        have h1 : (1 : BitVec IntKind.u32.bits).toNat = 1 := by decide
        have h1_le : (1 : BitVec IntKind.u32.bits) ≤ vin1 :=
          BitVec.le_def.mpr (by rw [h1]; exact hvin_pos)
        have hlt : 2 * (vin1 - 1).toNat + 1 < 2 * vin1.toNat + 1 := by
          rw [BitVec.toNat_sub_of_le h1_le, h1]
          omega
        have hm_step := hmeas_eq m2
          ((r1.set "n" (.int .u32 vin1) (.int .u32)).set "n" (.int .u32 (vin1 - 1)) (.int .u32))
          (vin1 - 1) (.int .u32 (vin1 - 1)) _ os1 hr2 hnr2 hs2 (by simp [FieldVals.set])
        have hbeq_false : ((vin1 - 1) == 0) = false := beq_false_of_ne hv1_ne0
        dsimp only at hm_step
        rw [hbeq_false] at hm_step
        simp only [Bool.false_eq_true, ↓reduceIte] at hm_step
        refine ⟨?_, sb, vin1 - 1, vout1, vals1.set "avail_in" (.int .u32 (vin1 - 1)),
          by simp only [RegEnv.lookup, List.take, List.zipWith, List.reverseAux, List.map,
            string_beq_eq_decide, String.reduceEq, decide_false, Bool.false_eq_true, ↓reduceIte, decide_true],
          hr2, ⟨.int .u32 (vin1 - 1), hnr2, hv1_ne0⟩, rfl, rfl, hm_step,
          by simp [FieldVals.set],
          by simp [FieldVals.set, hvo1], hs2⟩
        · rw [hm_step, hn1]; exact hlt
      · intro _
        vc_unfold_to_loop
        vc_arrow_read
        vc_unfold_to_loop
        exact ⟨vout1, rfl⟩
  case hg1 =>
    intro n sG ⟨sb1, vin1, vout1, vals1, hr0, hr1, ⟨nv1, hnr1⟩, hstk1, hos1, hn1, hvi1, hvo1, hs1⟩
    simp only [RegEnv.lookup, List.take, List.zipWith, List.reverseAux, List.map,
      string_beq_eq_decide, String.reduceEq, decide_false, Bool.false_eq_true, ↓reduceIte,
      decide_true, Option.some.injEq, Prod.mk.injEq] at hr0
    rcases hr0 with ⟨hpt0, _⟩
    injection hpt0 with hsb_eq
    subst sb1
    rcases sG with ⟨rG, stkG, mG, osG⟩
    dsimp only at hstk1 hos1 hr1 hnr1 hs1
    subst hstk1; subst hos1
    vc_unfold_to_loop
    rw [hnr1]
    vc_unfold_to_loop
    vc_arrow_read
    vc_unfold_to_loop
    rw [hnr1]
    vc_unfold_to_loop
    refine ⟨⟨vin1, rfl⟩, fun bv' heq_bv => ?_⟩
    rw [heq_bv]
    vc_unfold_to_loop
    have hnr2 : (rG.set "n" (.int .u32 vin1) (.int .u32)).lookup "n" =
        some (.int .u32 vin1, .int .u32) := RegEnv.lookup_set_eq _ hnr1
    have hr2 : (rG.set "n" (.int .u32 vin1) (.int .u32)).lookup "strm" =
        some (.ptr sb 0, .typedef "z_streamp" (.ptr (.typedef "z_stream" (.structTy "z_stream_s")))) := by
      rw [RegEnv.lookup_set_ne _ _ _ (by decide)]; exact hr1
    simp only [hreg_len, Nat.sub_self, List.drop_zero, List.map_nil]
    rw [hnr2]
    vc_unfold_to_loop
    constructor
    · intro hne
      have hvin_ne0 : vin1 ≠ 0 := by
        intro heq
        apply hne
        simp [heq]
      vc_unfold_to_loop
      have hm_eq := hmeas_eq mG (rG.set "n" (.int .u32 vin1) (.int .u32)) vin1 (.int .u32 vin1) _ osG
        hr2 hnr2 hs1 hvi1
      have hbeq_false : (vin1 == 0) = false := beq_false_of_ne hvin_ne0
      dsimp only at hm_eq
      rw [hbeq_false] at hm_eq
      simp only [Bool.false_eq_true, ↓reduceIte] at hm_eq
      refine ⟨?_, sb, vin1, vout1, vals1,
        by simp only [RegEnv.lookup, List.take, List.zipWith, List.reverseAux, List.map,
          string_beq_eq_decide, String.reduceEq, decide_false, Bool.false_eq_true, ↓reduceIte, decide_true],
        hr2, ⟨.int .u32 vin1, hnr2, hvin_ne0⟩, rfl, rfl, hm_eq, hvi1, hvo1, hs1⟩
      · rw [hm_eq]; exact hn1
    · intro _
      vc_unfold_to_loop
      vc_arrow_read
      vc_unfold_to_loop
      exact ⟨vout1, rfl⟩
  case hg2 =>
    intro n sG ⟨sb1, vin1, vout1, vals1, hr0, hr1, ⟨nv1, hnr1⟩, hstk1, hos1, hn1, hvi1, hvo1, hs1⟩
    simp only [RegEnv.lookup, List.take, List.zipWith, List.reverseAux, List.map,
      string_beq_eq_decide, String.reduceEq, decide_false, Bool.false_eq_true, ↓reduceIte,
      decide_true, Option.some.injEq, Prod.mk.injEq] at hr0
    rcases hr0 with ⟨hpt0, _⟩
    injection hpt0 with hsb_eq
    subst sb1
    rcases sG with ⟨rG, stkG, mG, osG⟩
    dsimp only at hstk1 hos1 hr1 hnr1 hs1
    subst hstk1; subst hos1
    vc_unfold_to_loop
    vc_arrow_write
    vc_unfold_to_loop
    vc_arrow_write
    refine ⟨⟨0, rfl⟩, fun m2 _ hs2 _ => ?_⟩
    vc_unfold_to_loop
    rw [hnr1]
    vc_unfold_to_loop
    rw [hnr1]
    vc_unfold_to_loop
    refine ⟨⟨0, rfl⟩, fun bv' heq_bv => ?_⟩
    rw [heq_bv]
    vc_unfold_to_loop
    simp only [hreg_len, Nat.sub_self, List.drop_zero, List.map_nil]
    rw [RegEnv.lookup_set_eq _ hnr1]
    vc_unfold_to_loop
    constructor
    · intro hne
      exfalso; apply hne; decide
    · intro _
      vc_unfold_to_loop
      vc_arrow_read
      vc_unfold_to_loop
      exact ⟨0, rfl⟩

private theorem smoke_gzstate_coexisting_offset0_fwd
    (prog : Prog) (cfg : PointerConfig) (contracts : ContractEnv) (baseEnv : Env)
    (htags : prog.tags = (progOfTUs Zlib.allFiles).tags)
    (m : Mem) (os : OSState) (gb : BlockId)
    (vmode : BitVec IntKind.i32.bits) (vhave : BitVec IntKind.u32.bits)
    (fv_state : FieldVals) (hmode : fv_state "mode" = some (.int .i32 vmode))
    (hs_state : StructAt prog.tags m gb 0 gzStateSchema true fv_state)
    (hs_x : StructAt prog.tags m gb 0 gzFileSchema true (FieldVals.empty.set "have" (.int .u32 vhave))) :
    vcExprR prog cfg contracts baseEnv
      { regs := [("state", .ptr gb 0, .ptr (.structTy "gz_state"))], stack := [], mem := m, os := os }
      [] [] (.arrow (.var "state") "mode") (fun v _ _ _ _ => v = .int .i32 vmode) ∧
    vcExprDiscard prog cfg contracts baseEnv
      { regs := [("state", .ptr gb 0, .ptr (.structTy "gz_state"))], stack := [], mem := m, os := os }
      [] [] (.assign .eq (.arrow (.var "state") "mode") (.lit 1 .i32 .none .dec none))
      (fun s' _ _ => ∃ m', s'.mem = m' ∧
        StructAt prog.tags m' gb 0 gzStateSchema true (fv_state.set "mode" (.int .i32 1))) ∧
    vcExprR prog cfg contracts baseEnv
      { regs := [("xf", .ptr gb 0, .typedef "gzFile" (.ptr (.structTy "gzFile_s")))], stack := [], mem := m, os := os }
      [] [] (.arrow (.var "xf") "have") (fun v _ _ _ _ => v = .int .u32 vhave) ∧
    vcExprDiscard prog cfg contracts baseEnv
      { regs := [("xf", .ptr gb 0, .typedef "gzFile" (.ptr (.structTy "gzFile_s")))], stack := [], mem := m, os := os }
      [] [] (.assign .eq (.arrow (.var "xf") "have") (.lit 0 .i32 .none .dec none))
      (fun s' _ _ => ∃ m', s'.mem = m' ∧
        StructAt prog.tags m' gb 0 gzFileSchema true
          ((FieldVals.empty.set "have" (.int .u32 vhave)).set "have" (.int .u32 0))) := by
  let _ := htags
  refine ⟨?_, ?_, ?_, ?_⟩
  · vc_arrow_read
    rfl
  · vc_arrow_write
    vc_unfold_to_loop
    vc_arrow_write
    vc_unfold_to_loop
    refine ⟨⟨1, rfl⟩, fun m' _ hs' _ => ⟨m', rfl, hs'⟩⟩
  · vc_arrow_read
    rfl
  · vc_arrow_write
    vc_unfold_to_loop
    vc_arrow_write
    vc_unfold_to_loop
    refine ⟨⟨0, rfl⟩, fun m' _ hs' _ => ⟨m', rfl, hs'⟩⟩

private theorem smoke_gzstate_coexisting_offset0
    (prog : Prog) (cfg : PointerConfig) (contracts : ContractEnv) (baseEnv : Env)
    (htags : prog.tags = (progOfTUs Zlib.allFiles).tags)
    (m : Mem) (os : OSState) (gb : BlockId)
    (vmode : BitVec IntKind.i32.bits) (vhave : BitVec IntKind.u32.bits)
    (fv_state : FieldVals) (hmode : fv_state "mode" = some (.int .i32 vmode))
    (hs_x : StructAt prog.tags m gb 0 gzFileSchema true (FieldVals.empty.set "have" (.int .u32 vhave)))
    (hs_state : StructAt prog.tags m gb 0 gzStateSchema true fv_state) :
    vcExprR prog cfg contracts baseEnv
      { regs := [("state", .ptr gb 0, .ptr (.structTy "gz_state"))], stack := [], mem := m, os := os }
      [] [] (.arrow (.var "state") "mode") (fun v _ _ _ _ => v = .int .i32 vmode) ∧
    vcExprDiscard prog cfg contracts baseEnv
      { regs := [("state", .ptr gb 0, .ptr (.structTy "gz_state"))], stack := [], mem := m, os := os }
      [] [] (.assign .eq (.arrow (.var "state") "mode") (.lit 1 .i32 .none .dec none))
      (fun s' _ _ => ∃ m', s'.mem = m' ∧
        StructAt prog.tags m' gb 0 gzStateSchema true (fv_state.set "mode" (.int .i32 1))) ∧
    vcExprR prog cfg contracts baseEnv
      { regs := [("xf", .ptr gb 0, .typedef "gzFile" (.ptr (.structTy "gzFile_s")))], stack := [], mem := m, os := os }
      [] [] (.arrow (.var "xf") "have") (fun v _ _ _ _ => v = .int .u32 vhave) ∧
    vcExprDiscard prog cfg contracts baseEnv
      { regs := [("xf", .ptr gb 0, .typedef "gzFile" (.ptr (.structTy "gzFile_s")))], stack := [], mem := m, os := os }
      [] [] (.assign .eq (.arrow (.var "xf") "have") (.lit 0 .i32 .none .dec none))
      (fun s' _ _ => ∃ m', s'.mem = m' ∧
        StructAt prog.tags m' gb 0 gzFileSchema true
          ((FieldVals.empty.set "have" (.int .u32 vhave)).set "have" (.int .u32 0))) ∧
    vcExprDiscard prog cfg contracts baseEnv
      { regs := [("xf", .ptr gb 0, .typedef "gzFile" (.ptr (.structTy "gzFile_s")))], stack := [], mem := m, os := os }
      [] [] (.assign .eq (.arrow (.var "xf") "have") (.lit 2 .i32 .none .dec none))
      (fun s' _ _ => ∃ m', s'.mem = m' ∧
        StructAt prog.tags m' gb 0 gzFileSchema true (FieldVals.empty.set "have" (.int .u32 2))) := by
  have hgzFileOK : StructLayoutOK prog.tags gzFileSchema := by
    rw [htags]; exact gzFileLayoutOK
  have hfwd := smoke_gzstate_coexisting_offset0_fwd prog cfg contracts baseEnv htags m os gb
    vmode vhave fv_state hmode hs_state hs_x
  have _ := hfwd.1
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · vc_arrow_read
    rfl
  · vc_arrow_write
    vc_unfold_to_loop
    vc_arrow_write
    vc_unfold_to_loop
    refine ⟨⟨1, rfl⟩, fun m' _ hs' _ => ⟨m', rfl, hs'⟩⟩
  · vc_arrow_read
    rfl
  · vc_arrow_write
    vc_unfold_to_loop
    vc_arrow_write
    vc_unfold_to_loop
    refine ⟨⟨0, rfl⟩, fun m' _ hs' _ => ⟨m', rfl, hs'⟩⟩
  · have hs_x_member : StructAt prog.tags m gb 0 gzFileSchema true FieldVals.empty := by
      simpa using gzState_x_member hs_state hgzFileOK
    clear hfwd hs_x
    vc_arrow_write
    vc_unfold_to_loop
    vc_arrow_write
    vc_unfold_to_loop
    refine ⟨⟨2, rfl⟩, fun m' _ hs' _ => ⟨m', rfl, hs'⟩⟩

private theorem smoke_codes_slice_offset_norm_and_hold_addEq
    (prog : Prog) (cfg : PointerConfig) (contracts : ContractEnv) (baseEnv : Env)
    (htags : prog.tags = (progOfTUs Zlib.allFiles).tags)
    (m : Mem) (os : OSState) (b : BlockId) (off : Int64)
    (vhold : BitVec IntKind.u64.bits) (vop : BitVec IntKind.u8.bits)
    (vals : FieldVals) (hhold : vals "hold" = some (.int .u64 vhold))
    (hs : StructAt prog.tags m b off inflateStateSchema true vals)
    (i : Nat) (hi : i < 1732) :
    (StructAt prog.tags m b
        (Int64.ofInt (off.toInt + 1384 + (i * 4 : Nat)))
        codeCTySchema false (FieldVals.empty.set "op" (.int .u8 vop)) →
      vcExprR prog cfg contracts baseEnv
        { regs := [("here", .ptr b (Int64.ofInt (off.toInt + 1384 + (i * 4 : Nat))), .ptr (.const_ codeCTy))],
          stack := [], mem := m, os := os }
        [] [] (.arrow (.var "here") "op") (fun v _ _ _ _ => v = .int .u8 vop)) ∧
    vcExprDiscard prog cfg contracts baseEnv
      { regs := [("state", .ptr b off, .ptr (.structTy "inflate_state"))],
        stack := [], mem := m, os := os }
      [] [] (.assign .addEq (.arrow (.var "state") "hold") (.lit 7 .i32 .none .dec none))
      (fun s' _ _ => ∃ m', s'.mem = m' ∧
        StructAt prog.tags m' b off inflateStateSchema true (vals.set "hold" (.int .u64 (vhold + 7)))) ∧
    StructAt prog.tags m b (Int64.ofInt (off.toInt + 1384 + (i * 4 : Nat)))
      codeCTySchema true FieldVals.empty := by
  refine ⟨?_, ?_, ?_⟩
  · intro _hcode
    vc_arrow_read
    rfl
  · vc_arrow_write
    vc_unfold_to_loop
    vc_arrow_write
    vc_unfold_to_loop
    have h7 : BitVec.ofInt IntKind.u64.bits (BitVec.ofInt IntKind.i32.bits 7).toInt =
        (7 : BitVec IntKind.u64.bits) := by decide
    rw [h7]
    refine ⟨⟨vhold + 7, rfl⟩, fun m' _ hs' _ => ⟨m', rfl, hs'⟩⟩
  · have hs0 : StructAt (progOfTUs Zlib.allFiles).tags m b off inflateStateSchema true vals :=
      htags ▸ hs
    have hcode_raw := (inflateState_codes_slice hs0).elemStructAt codeCTyLayoutOK rfl hi
    have hcode_norm := hcode_raw.of_off_eq (int64_ofInt_add_assoc off.toInt 1384 (i * 4 : Nat))
    exact htags.symm ▸ hcode_norm

end SmokeTests

end Zlib.Proof

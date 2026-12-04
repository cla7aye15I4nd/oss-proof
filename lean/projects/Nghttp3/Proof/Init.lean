import Nghttp3.Safety
import VCGen.Call
import Nghttp3.Proof.Linkage

set_option maxRecDepth 20000

namespace Nghttp3.Proof

open Linkage

open Nghttp3.Err Nghttp3.Debug Nghttp3.Vec Nghttp3.Mem Nghttp3.Buf Nghttp3.Range Nghttp3.Opl Nghttp3.Str Nghttp3.Conv Nghttp3.Lib.Settings Nghttp3.Lib.Ringbuf Nghttp3.Lib.Rcbuf Nghttp3.Lib.Callbacks Nghttp3.Lib.Ratelim Nghttp3.Lib.Http C99 Machine C99.Sem C99.Spec Nghttp3.Spec Nghttp3.Version

abbrev versionTy := CTy.typedef "nghttp3_info" (.structTy "nghttp3_info")
abbrev memTy := CTy.typedef "nghttp3_mem" (.structTy "nghttp3_mem")
abbrev bufTy := CTy.typedef "nghttp3_buf" (.structTy "nghttp3_buf")
abbrev rangeTy := CTy.typedef "nghttp3_range" (.structTy "nghttp3_range")
abbrev oplEntryTy := CTy.typedef "nghttp3_opl_entry" (.structTy "nghttp3_opl_entry")
abbrev oplTy := CTy.typedef "nghttp3_opl" (.structTy "nghttp3_opl")
abbrev settingsTy := CTy.typedef "nghttp3_settings" (.structTy "nghttp3_settings")
abbrev ringbufTy := CTy.typedef "nghttp3_ringbuf" (.structTy "nghttp3_ringbuf")
abbrev rcbufTy := CTy.typedef "nghttp3_rcbuf" (.structTy "nghttp3_rcbuf")
abbrev callbacksTy := CTy.typedef "nghttp3_callbacks" (.structTy "nghttp3_callbacks")
abbrev ratelimTy := CTy.typedef "nghttp3_ratelim" (.structTy "nghttp3_ratelim")
abbrev priTy := CTy.typedef "nghttp3_pri" (.structTy "nghttp3_pri")
abbrev httpStateTy := CTy.typedef "nghttp3_http_state" (.structTy "nghttp3_http_state")
abbrev u8Ty := CTy.typedef "uint8_t" (.int .u8)
abbrev u64Ty := CTy.typedef "uint64_t" (.int .u64)
abbrev i8sTy := CTy.typedef "int8_t" (CTy.typedef "__int8_t" (.int .i8))
abbrev u8sTy := CTy.typedef "uint8_t" (CTy.typedef "__uint8_t" (.int .u8))
abbrev i32sTy := CTy.typedef "int32_t" (CTy.typedef "__int32_t" (.int .i32))
abbrev u32sTy := CTy.typedef "uint32_t" (CTy.typedef "__uint32_t" (.int .u32))
abbrev i64sTy := CTy.typedef "int64_t" (CTy.typedef "__int64_t" (.int .i64))
abbrev u64sTy := CTy.typedef "uint64_t" (CTy.typedef "__uint64_t" (.int .u64))
abbrev tstampTy := CTy.typedef "nghttp3_tstamp" u64sTy
abbrev qpackStratTy := CTy.typedef "nghttp3_qpack_indexing_strat" (.enumTy "nghttp3_qpack_indexing_strat")
abbrev inibufTy := CTy.const_ u8Ty
abbrev downcaseTblTy := CTy.array (.const_ u8Ty) (some 256)
abbrev i8TblTy := CTy.array (.const_ i8sTy) (some 256)

def downcaseByte (b : Nat) : UInt8 :=
  if 0x41 ≤ b ∧ b ≤ 0x5A then UInt8.ofNat (b + 0x20) else UInt8.ofNat b

private def initI8Byte? : InitVal → Option UInt8
  | .expr (.lit v .i32 _ _ _) =>
    if -128 ≤ v ∧ v ≤ 127 then some (UInt8.ofNat (BitVec.ofInt 8 v).toNat) else none
  | .expr (.unary .neg (.lit v .i32 _ _ _)) =>
    if -128 ≤ -v ∧ -v ≤ 127 ∧ -2147483647 ≤ v ∧ v ≤ 2147483647 then
      some (UInt8.ofNat (BitVec.ofInt 8 (-v)).toNat)
    else none
  | _ => none

def validAuthBytes : List UInt8 :=
  (httpTU_global_VALID_AUTHORITY_CHARS.init?.bind fun | .list xs => xs.mapM initI8Byte? | _ => none).getD []
def validAuthByte (i : Nat) : UInt8 := validAuthBytes[i]?.getD 0
def validTokenBytes : List UInt8 :=
  (httpTU_global_VALID_TOKEN_CHARS.init?.bind fun | .list xs => xs.mapM initI8Byte? | _ => none).getD []
def validTokenByte (i : Nat) : UInt8 := validTokenBytes[i]?.getD 0
def validPathByte (i : Nat) : UInt8 :=
  UInt8.ofNat (BitVec.ofInt 8 (httpTU_vals_VALID_PATH_CHARS[i]?.getD 0)).toNat
def validHdNameBytes : List UInt8 :=
  (httpTU_global_VALID_HD_NAME_CHARS.init?.bind fun | .list xs => xs.mapM initI8Byte? | _ => none).getD []
def validHdNameByte (i : Nat) : UInt8 := validHdNameBytes[i]?.getD 0
def validHdValByte (i : Nat) : UInt8 :=
  UInt8.ofNat (BitVec.ofInt 8 (httpTU_vals_VALID_HD_VALUE_CHARS[i]?.getD 0)).toNat

private abbrev versionInit := versionTU_global_version.init?.get (by rfl)
private abbrev memDefaultInit := memTU_global_mem_default.init?.get (by rfl)
private abbrev fields : List (String × CTy) :=
  [("age", .int .i32), ("version_num", .int .i32), ("version_str", .ptr (.const_ (.int .i8)))]
private abbrev vecFields : List (String × CTy) :=
  [("base", .ptr u8Ty), ("len", .typedef "size_t" (.int .u64))]
private abbrev bufFields : List (String × CTy) :=
  [("begin", .ptr u8Ty), ("end", .ptr u8Ty), ("pos", .ptr u8Ty), ("last", .ptr u8Ty)]
private abbrev rangeFields : List (String × CTy) :=
  [("begin", u64Ty), ("end", u64Ty)]
private abbrev oplEntryFields : List (String × CTy) :=
  [("next", .ptr oplEntryTy)]
private abbrev oplFields : List (String × CTy) :=
  [("head", .ptr oplEntryTy)]
private abbrev sizeTy := CTy.typedef "size_t" (.int .u64)
private abbrev memFields : List (String × CTy) :=
  [("user_data", .ptr .void),
   ("malloc", .typedef "nghttp3_malloc" (.fnPtr (.ptr .void) [sizeTy, .ptr .void] false)),
   ("free", .typedef "nghttp3_free" (.fnPtr .void [.ptr .void, .ptr .void] false)),
   ("calloc", .typedef "nghttp3_calloc" (.fnPtr (.ptr .void) [sizeTy, sizeTy, .ptr .void] false)),
   ("realloc", .typedef "nghttp3_realloc" (.fnPtr (.ptr .void) [.ptr .void, sizeTy, .ptr .void] false))]
private abbrev vecFieldsS : List (String × CTy) :=
  [("base", .ptr u8sTy), ("len", sizeTy)]
private abbrev qpackStratItems : List (String × Option Int) :=
  [("NGHTTP3_QPACK_INDEXING_STRAT_NONE", none), ("NGHTTP3_QPACK_INDEXING_STRAT_EAGER", none)]
private abbrev settingsFields : List (String × CTy) :=
  [("max_field_section_size", u64sTy),
   ("qpack_max_dtable_capacity", sizeTy),
   ("qpack_encoder_max_dtable_capacity", sizeTy),
   ("qpack_blocked_streams", sizeTy),
   ("enable_connect_protocol", u8sTy),
   ("h3_datagram", u8sTy),
   ("origin_list", .ptr (.const_ (.typedef "nghttp3_vec" (.structTy "nghttp3_vec")))),
   ("glitch_ratelim_burst", u64sTy),
   ("glitch_ratelim_rate", u64sTy),
   ("qpack_indexing_strat", qpackStratTy)]

private abbrev ringbufFields : List (String × CTy) :=
  [("buf", .ptr u8sTy),
   ("mem", .ptr (.const_ memTy)),
   ("nmemb", sizeTy),
   ("size", sizeTy),
   ("first", sizeTy),
   ("len", sizeTy)]
private abbrev rcbufFields : List (String × CTy) :=
  [("mem", .ptr (.const_ memTy)), ("base", .ptr u8sTy), ("len", sizeTy), ("ref", i32sTy)]
private abbrev protoSettingsFields : List (String × CTy) :=
  [("max_field_section_size", u64sTy), ("qpack_max_dtable_capacity", sizeTy),
   ("qpack_blocked_streams", sizeTy), ("enable_connect_protocol", u8sTy), ("h3_datagram", u8sTy)]
private abbrev connTy := CTy.typedef "nghttp3_conn" (.structTy "nghttp3_conn")
private abbrev protoSettingsTy := CTy.typedef "nghttp3_proto_settings" (.structTy "nghttp3_proto_settings")
private abbrev callbacksFields : List (String × CTy) :=
  [("acked_stream_data", .typedef "nghttp3_acked_stream_data" (.fnPtr (.int .i32) [.ptr connTy, i64sTy, u64sTy, .ptr .void, .ptr .void] false)),
   ("stream_close", .typedef "nghttp3_stream_close" (.fnPtr (.int .i32) [.ptr connTy, i64sTy, u64sTy, .ptr .void, .ptr .void] false)),
   ("recv_data", .typedef "nghttp3_recv_data" (.fnPtr (.int .i32) [.ptr connTy, i64sTy, .ptr (.const_ u8sTy), sizeTy, .ptr .void, .ptr .void] false)),
   ("deferred_consume", .typedef "nghttp3_deferred_consume" (.fnPtr (.int .i32) [.ptr connTy, i64sTy, sizeTy, .ptr .void, .ptr .void] false)),
   ("begin_headers", .typedef "nghttp3_begin_headers" (.fnPtr (.int .i32) [.ptr connTy, i64sTy, .ptr .void, .ptr .void] false)),
   ("recv_header", .typedef "nghttp3_recv_header" (.fnPtr (.int .i32) [.ptr connTy, i64sTy, i32sTy, .ptr rcbufTy, .ptr rcbufTy, u8sTy, .ptr .void, .ptr .void] false)),
   ("end_headers", .typedef "nghttp3_end_headers" (.fnPtr (.int .i32) [.ptr connTy, i64sTy, .int .i32, .ptr .void, .ptr .void] false)),
   ("begin_trailers", .typedef "nghttp3_begin_headers" (.fnPtr (.int .i32) [.ptr connTy, i64sTy, .ptr .void, .ptr .void] false)),
   ("recv_trailer", .typedef "nghttp3_recv_header" (.fnPtr (.int .i32) [.ptr connTy, i64sTy, i32sTy, .ptr rcbufTy, .ptr rcbufTy, u8sTy, .ptr .void, .ptr .void] false)),
   ("end_trailers", .typedef "nghttp3_end_headers" (.fnPtr (.int .i32) [.ptr connTy, i64sTy, .int .i32, .ptr .void, .ptr .void] false)),
   ("stop_sending", .typedef "nghttp3_stop_sending" (.fnPtr (.int .i32) [.ptr connTy, i64sTy, u64sTy, .ptr .void, .ptr .void] false)),
   ("end_stream", .typedef "nghttp3_end_stream" (.fnPtr (.int .i32) [.ptr connTy, i64sTy, .ptr .void, .ptr .void] false)),
   ("reset_stream", .typedef "nghttp3_reset_stream" (.fnPtr (.int .i32) [.ptr connTy, i64sTy, u64sTy, .ptr .void, .ptr .void] false)),
   ("shutdown", .typedef "nghttp3_shutdown" (.fnPtr (.int .i32) [.ptr connTy, i64sTy, .ptr .void] false)),
   ("recv_settings", .typedef "nghttp3_recv_settings" (.fnPtr (.int .i32) [.ptr connTy, .ptr (.const_ settingsTy), .ptr .void] false)),
   ("recv_origin", .typedef "nghttp3_recv_origin" (.fnPtr (.int .i32) [.ptr connTy, .ptr (.const_ u8sTy), sizeTy, .ptr .void] false)),
   ("end_origin", .typedef "nghttp3_end_origin" (.fnPtr (.int .i32) [.ptr connTy, .ptr .void] false)),
   ("rand", .typedef "nghttp3_rand" (.fnPtr .void [.ptr u8sTy, sizeTy] false)),
   ("recv_settings2", .typedef "nghttp3_recv_settings2" (.fnPtr (.int .i32) [.ptr connTy, .ptr (.const_ protoSettingsTy), .ptr .void] false)),
   ("stream_close2", .typedef "nghttp3_stream_close2" (.fnPtr (.int .i32) [.ptr connTy, u32sTy, i64sTy, u64sTy, u64sTy, .ptr .void, .ptr .void] false))]
private abbrev ratelimFields : List (String × CTy) :=
  [("burst", u64sTy), ("rate", u64sTy), ("tokens", u64sTy), ("carry", u64sTy), ("ts", tstampTy)]
private abbrev priFields : List (String × CTy) :=
  [("urgency", u32sTy), ("inc", u8sTy)]
private abbrev httpStateFields : List (String × CTy) :=
  [("content_length", i64sTy), ("recv_content_length", i64sTy), ("pri", priTy),
   ("status_code", i32sTy), ("flags", u32sTy)]

private theorem baseProg_tags_len : baseProg.tags.length = 69 := rfl

def isNgEnum (x : String) : Bool :=
  match x.toList with
  | 'N' :: 'G' :: 'H' :: 'T' :: 'T' :: 'P' :: '3' :: '_' :: _ => true
  | 'S' :: 'F' :: 'P' :: 'A' :: 'R' :: 'S' :: 'E' :: '_' :: _ => true
  | _ => false

private def allEnumsPrefixed : TypeEnv → Bool
  | [] => true
  | (_, .enumDef items _) :: rest =>
    items.all (fun (k, _) => isNgEnum k) && allEnumsPrefixed rest
  | _ :: rest => allEnumsPrefixed rest

private theorem enumConst_scan_none (rest : TypeEnv) (x : String)
    (hrest : enumConst? rest x = none) :
    ∀ (nextVal : Int) (items : List (String × Option Int)),
      items.all (fun (k, _) => isNgEnum k) = true →
      isNgEnum x = false →
      enumConst?.scan rest x nextVal items = none
  | _, [], _, _ => by unfold enumConst?.scan; exact hrest
  | nextVal, (k, v?) :: tl, hall, hx => by
    simp only [List.all_cons, Bool.and_eq_true] at hall
    have hne : (k == x) = false := beq_false_of_ne fun heq => by
      subst heq; rw [hall.1] at hx; cases hx
    simp only [enumConst?.scan, hne, Bool.false_eq_true, ↓reduceIte]
    exact enumConst_scan_none rest x hrest (v?.getD nextVal + 1) tl hall.2 hx

private theorem enumConst_none_of_allEnumsPrefixed :
    ∀ (tags : TypeEnv) (x : String),
      allEnumsPrefixed tags = true →
      isNgEnum x = false →
      enumConst? tags x = none
  | [], _, _, _ => by unfold enumConst?; rfl
  | (_, .enumDef items _) :: rest, x, hall, hx => by
    simp only [allEnumsPrefixed, Bool.and_eq_true] at hall
    unfold enumConst?
    exact enumConst_scan_none rest x
      (enumConst_none_of_allEnumsPrefixed rest x hall.2 hx) 0 items hall.1 hx
  | (_, .structDef _ _) :: rest, x, hall, hx => by
    unfold enumConst?
    exact enumConst_none_of_allEnumsPrefixed rest x hall hx
  | (_, .unionDef _ _) :: rest, x, hall, hx => by
    unfold enumConst?
    exact enumConst_none_of_allEnumsPrefixed rest x hall hx

private theorem baseProg_enumConst_none (x : String) (hx : isNgEnum x = false) :
    enumConst? baseProg.tags x = none :=
  enumConst_none_of_allEnumsPrefixed baseProg.tags x (by decide) hx

private theorem object_size : max 1 (sizeofTy baseProg.tags (resolveDeclTy versionTU_global_version.ty versionTU_global_version.init?)) = 16 := by
  simp only [sizeofTy, sizeofAux, sizeofStructFields, alignofAux,
    resolveDeclTy, versionTU_global_version, baseProg_tags_len,
    show baseProg.tags.lookup "nghttp3_info" = some (.structDef fields) from rfl,
    alignUp, IntKind.bytes, IntKind.align, IntKind.bits]
  rfl

private theorem object_align : max 1 (alignofTy baseProg.tags (resolveDeclTy versionTU_global_version.ty versionTU_global_version.init?)) = 8 := by
  simp only [alignofTy, alignofAux, alignofFields, resolveDeclTy, versionTU_global_version,
    baseProg_tags_len,
    show baseProg.tags.lookup "nghttp3_info" = some (.structDef fields) from rfl,
    IntKind.align, IntKind.bytes, IntKind.bits]
  rfl

private theorem mem_object_size : max 1 (sizeofTy baseProg.tags (resolveDeclTy memTU_global_mem_default.ty memTU_global_mem_default.init?)) = 40 := by
  simp only [sizeofTy, sizeofAux, sizeofStructFields, alignofAux,
    resolveDeclTy, memTU_global_mem_default, baseProg_tags_len,
    show baseProg.tags.lookup "nghttp3_mem" = some (.structDef memFields) from rfl,
    alignUp]
  rfl

private theorem mem_object_align : max 1 (alignofTy baseProg.tags (resolveDeclTy memTU_global_mem_default.ty memTU_global_mem_default.init?)) = 8 := by
  simp only [alignofTy, alignofAux, alignofFields, resolveDeclTy, memTU_global_mem_default,
    baseProg_tags_len,
    show baseProg.tags.lookup "nghttp3_mem" = some (.structDef memFields) from rfl]
  rfl

private theorem inibuf_object_size : max 1 (sizeofTy baseProg.tags (resolveDeclTy bufTU_global_inibuf.ty bufTU_global_inibuf.init?)) = 1 := by
  simp only [sizeofTy, sizeofAux, resolveDeclTy, bufTU_global_inibuf, IntKind.bytes, IntKind.bits]
  rfl

private theorem inibuf_object_align : max 1 (alignofTy baseProg.tags (resolveDeclTy bufTU_global_inibuf.ty bufTU_global_inibuf.init?)) = 1 := by
  simp only [alignofTy, alignofAux, resolveDeclTy, bufTU_global_inibuf, IntKind.align, IntKind.bytes, IntKind.bits]
  rfl

private theorem mem_eq_of {m1 m2 : Mem}
    (hb : ∀ x, m1.blocks x = m2.blocks x) (hn : m1.nextBlock = m2.nextBlock) : m1 = m2 := by
  cases m1; cases m2; simp only [Mem.mk.injEq]; exact ⟨funext hb, hn⟩

/-- The initialized blocks for errno, version, its string, mem_default, inibuf, and 256-byte lookup tables. -/
private abbrev errnoMem (e : UInt64) (he : e.toNat % 4 = 0) :=
  (Mem.empty.alloc 4 4 .rw .global e (fun _ => .byte 0) (by decide) (by decide) he).2
private abbrev objectMem (m : Mem) (g : UInt64) (hg : g.toNat % 8 = 0) :=
  (m.alloc 16 8 .rw .global g (fun _ => .byte 0) (by decide) (by decide) hg).2
private abbrev stringMem (m : Mem) (s : UInt64) :=
  (m.alloc 8 1 .ro .global s (fun i => .byte (("1.19.90".toUTF8[i]?).getD 0))
    (by decide) (by decide) (Nat.mod_one _)).2
private abbrev memDefaultObjMem (m : Mem) (g : UInt64) (hg : g.toNat % 8 = 0) :=
  (m.alloc 40 8 .rw .global g (fun _ => .byte 0) (by decide) (by decide) hg).2
private abbrev inibufRawMem (m : Mem) (g : UInt64) :=
  (m.alloc 1 1 .rw .global g (fun _ => .byte 0) (by decide) (by decide) (Nat.mod_one _)).2
private abbrev tblMem (m : Mem) (g : UInt64) (f : Nat → UInt8) :=
  (m.alloc 256 1 .ro .global g
    (fun i => if i < 256 then .byte (f i) else .byte 0)
    (by decide) (by decide) (Nat.mod_one _)).2

private def markRo (m : Mem) (bid : BlockId) : Mem :=
  { m with
    blocks := fun x => if x == bid then (m.blocks bid).map ({ · with perm := .ro }) else m.blocks x
    fresh := fun x hx => by
      by_cases hxb : x == bid
      · have heq : x = bid := beq_iff_eq.mp hxb
        subst heq
        simp [m.fresh x hx]
      · simp [hxb, m.fresh x hx] }

private theorem allocVarInit_intSeq_256 (prog : Prog) (env : Env) (m_pre : Mem)
    (gb str : Nat → UInt64) (idx ns : Nat) (d : VarDecl) (rad : LitRadix)
    (k : IntKind) (elemTy : CTy) (vals : Array Int) (f : Nat → UInt8)
    (hty : resolveDeclTy d.ty d.init? = .array (.const_ elemTy) (some 256))
    (hinit : d.init? = some (.intSeq rad vals))
    (hleaf : (CTy.array (.const_ elemTy) (some 256)).arrayLeafIntKind? = some k)
    (hsz : max 1 (sizeofTy prog.tags (.array (.const_ elemTy) (some 256))) = 256)
    (hal : max 1 (alignofTy prog.tags (.array (.const_ elemTy) (some 256))) = 1)
    (hro : (CTy.array (.const_ elemTy) (some 256)).isReadOnly = true)
    (hbytes : (vals.toList.flatMap fun v => Mem.encodeInt k (BitVec.ofInt k.bits v)) =
      (List.range 256).map (fun i => MemByte.byte (f i))) :
    allocVarInit prog env m_pre gb str idx ns d =
      some (m_pre.nextBlock, .array (.const_ elemTy) (some 256), tblMem m_pre (gb idx) f, ns) := by
  unfold allocVarInit
  dsimp only
  rw [hty, hsz, hal]
  let bid := m_pre.nextBlock
  let m_raw := (m_pre.alloc 256 1 .rw .global (gb idx) (fun _ => .byte 0)
    (by decide) (by decide) (Nat.mod_one _)).2
  have halloc : allocChecked m_pre 256 1 .rw .global (gb idx) (fun _ => .byte 0) = some (bid, m_raw) := by
    unfold allocChecked
    simp only [show (256 : Nat) < ptrDiffLimit by decide, show (0 : Nat) < 1 by decide,
      Nat.mod_one, ↓reduceDIte]
    rfl
  rw [halloc]
  dsimp only [bind, Option.bind]
  rw [hinit]
  have hwi : writeInitVal prog env m_raw str bid 0 (.array (.const_ elemTy) (some 256))
      (.intSeq rad vals) ns =
      (m_raw.writeBytes bid 0 ((List.range 256).map fun i => MemByte.byte (f i))).map (·, ns) := by
    unfold writeInitVal
    dsimp only [CTy.unqual]
    rw [hleaf]
    dsimp only
    rw [hbytes]
  dsimp only
  rw [hwi]
  let blk_zero : Block :=
    { size := 256, align := 1, perm := .rw, kind := .global, baseAddr := gb idx,
      bytes := fun _ => .byte 0, sizeLt := by decide, alignPos := by decide,
      baseAligned := Nat.mod_one _ }
  let blk_rw : Block :=
    { size := 256, align := 1, perm := .rw, kind := .global, baseAddr := gb idx,
      bytes := fun i => if i < 256 then .byte (f i) else .byte 0,
      sizeLt := by decide, alignPos := by decide, baseAligned := Nat.mod_one _ }
  let m_rw := (m_pre.alloc 256 1 .rw .global (gb idx)
    (fun i => if i < 256 then .byte (f i) else .byte 0)
    (by decide) (by decide) (Nat.mod_one _)).2
  have hraw_bid : m_raw.blocks bid = some blk_zero := by
    show (if bid == m_pre.nextBlock then some blk_zero else m_pre.blocks bid) = some blk_zero
    simp [bid]
  have hwb : m_raw.writeBytes bid 0 ((List.range 256).map fun i => MemByte.byte (f i)) = some m_rw := by
    unfold Mem.writeBytes
    split
    · rename_i hnone; rw [hraw_bid] at hnone; cases hnone
    · rename_i blk hsome
      rw [hraw_bid] at hsome; injection hsome with hbeq; subst hbeq
      simp only [blk_zero, Mem.inBounds, List.length_map, List.length_range,
        show (0 : Int64).toInt = 0 from rfl, Int.toNat_zero, Nat.zero_add,
        beq_self_eq_true, show (0 : Int) ≤ 0 from by decide,
        show (256 : Nat) ≤ 256 from Nat.le_refl 256, decide_true, Bool.and_self, ↓reduceIte]
      congr 1
      apply mem_eq_of
      · intro x
        by_cases hx : x = bid
        · subst hx
          have h_rw : m_rw.blocks bid = some blk_rw := by
            show (if bid == m_pre.nextBlock then some blk_rw else m_pre.blocks bid) = some blk_rw
            simp [bid]
          simp only [beq_self_eq_true, ↓reduceIte, h_rw, blk_rw, Option.some.injEq, Block.mk.injEq, true_and]
          funext i
          by_cases hi : i < 256
          · simp only [Nat.zero_le, true_and, hi, ↓reduceIte, Nat.sub_zero,
              List.getElem?_map, List.getElem?_range hi, Option.map_some, Option.getD_some]
          · simp only [Nat.zero_le, true_and, hi, ↓reduceIte]
        · have hxf : (x == bid) = false := beq_false_of_ne hx
          simp only [hxf, Bool.false_eq_true, ↓reduceIte]
          have hl : m_raw.blocks x = m_pre.blocks x := by
            show (if x == m_pre.nextBlock then _ else m_pre.blocks x) = _; simp [show (x == m_pre.nextBlock) = false from hxf]
          have hr : m_rw.blocks x = m_pre.blocks x := by
            show (if x == m_pre.nextBlock then _ else m_pre.blocks x) = _; simp [show (x == m_pre.nextBlock) = false from hxf]
          exact hl.trans hr.symm
      · rfl
  rw [hwb]
  dsimp only [Option.map, pure, Pure.pure]
  rw [hro]
  congr 1
  simp only [Prod.mk.injEq, true_and, and_true, ↓reduceIte]
  refine ⟨rfl, ?_⟩
  apply mem_eq_of
  · intro x
    by_cases hx : x = bid
    · subst hx
      have h_rw : m_rw.blocks bid = some blk_rw := by
        show (if bid == m_pre.nextBlock then some blk_rw else m_pre.blocks bid) = some blk_rw
        simp [bid]
      have h_ro : (tblMem m_pre (gb idx) f).blocks bid = some { blk_rw with perm := .ro } := by
        show (if bid == m_pre.nextBlock then some { blk_rw with perm := .ro } else m_pre.blocks bid) = _
        simp [bid]
      simp only [beq_self_eq_true, ↓reduceIte, h_rw, h_ro]
    · have hxf : (x == bid) = false := beq_false_of_ne hx
      have hxrw : m_rw.blocks x = m_pre.blocks x := by
        show (if x == m_pre.nextBlock then _ else m_pre.blocks x) = _; simp [show (x == m_pre.nextBlock) = false from hxf]
      have hxro : (tblMem m_pre (gb idx) f).blocks x = m_pre.blocks x := by
        show (if x == m_pre.nextBlock then _ else m_pre.blocks x) = _; simp [show (x == m_pre.nextBlock) = false from hxf]
      simp only [hxf, Bool.false_eq_true, ↓reduceIte, hxrw, hxro]
  · rfl

private theorem writeInitVal_i8_elem (prog : Prog) (env : Env) (m : Mem) (str : Nat → UInt64)
    (bid : BlockId) (k : Nat) (iv : InitVal) (bval : UInt8) (ns : Nat)
    (blk : Block)
    (hb : m.blocks bid = some blk) (hsz : blk.size = 256) (hperm : blk.perm = .rw)
    (hk : k < 256) (hbyte : initI8Byte? iv = some bval) :
    ∃ m1, writeInitVal prog env m str bid (Int64.ofInt (k : Int)) (.const_ i8sTy) iv ns = some (m1, ns) ∧
      m1.nextBlock = m.nextBlock ∧
      (∀ x, x ≠ bid → m1.blocks x = m.blocks x) ∧
      m1.blocks bid = some { blk with bytes := fun j => if j = k then .byte bval else blk.bytes j } := by
  have hk_off : (Int64.ofInt (k : Int)).toInt = (k : Int) :=
    C99.Proof.int64_ofInt_toInt (by omega) (by omega)
  have henc_val : ∀ v : Int, -128 ≤ v → v ≤ 127 →
      Mem.encodeInt .i8 (BitVec.ofInt IntKind.i8.bits v) = [.byte (UInt8.ofNat (BitVec.ofInt 8 v).toNat)] := by
    intro v _ _
    unfold Mem.encodeInt
    simp only [show IntKind.i8.bytes = 1 from rfl, List.range, List.range.loop, List.map,
      Nat.mul_zero, Nat.shiftRight_zero]
    congr 2
    have hlt : (BitVec.ofInt 8 v).toNat < 256 := (BitVec.ofInt 8 v).isLt
    change UInt8.ofNat ((BitVec.ofInt 8 v).toNat % 256) = UInt8.ofNat (BitVec.ofInt 8 v).toNat
    rw [Nat.mod_eq_of_lt hlt]
  have htoInt32 : ∀ v : Int, -2147483647 ≤ v → v ≤ 2147483647 →
      (BitVec.ofInt IntKind.i32.bits v).toInt = v := by
    intro v hlo hhi
    change (BitVec.ofInt 32 v).toInt = v
    rw [BitVec.toInt_ofInt, Int.bmod]
    have : (2 : Nat) ^ 32 = 4294967296 := by decide
    omega
  have hwrite_byte : ∀ v : Int, -128 ≤ v → v ≤ 127 →
      bval = UInt8.ofNat (BitVec.ofInt 8 v).toNat →
      ∃ m1, writeVal m bid (Int64.ofInt (k : Int)) i8sTy (.int .i32 (BitVec.ofInt IntKind.i32.bits v)) = some m1 ∧
        m1.nextBlock = m.nextBlock ∧
        (∀ x, x ≠ bid → m1.blocks x = m.blocks x) ∧
        m1.blocks bid = some { blk with bytes := fun j => if j = k then .byte bval else blk.bytes j } := by
    intro v hlo hhi hbv
    have hv32 := htoInt32 v (by omega) (by omega)
    have hwb : ∃ m1, m.writeBytes bid (Int64.ofInt (k : Int)) [.byte bval] = some m1 ∧
        m1.nextBlock = m.nextBlock ∧
        (∀ x, x ≠ bid → m1.blocks x = m.blocks x) ∧
        m1.blocks bid = some { blk with bytes := fun j => if j = k then .byte bval else blk.bytes j } := by
      unfold Mem.writeBytes
      split
      · rename_i hnone; rw [hb] at hnone; cases hnone
      · rename_i blk' hsome
        rw [hb] at hsome; injection hsome with hbeq; subst hbeq
        simp only [hperm, Mem.inBounds, hk_off, Int.toNat_natCast, hsz, List.length_singleton,
          beq_self_eq_true, show (0 : Int) ≤ (k : Int) by omega, show k + 1 ≤ 256 by omega,
          decide_true, Bool.and_self, ↓reduceIte]
        refine ⟨_, rfl, rfl, fun x hx => ?_, ?_⟩
        · simp [beq_false_of_ne hx]
        · simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq, Block.mk.injEq, true_and]
          funext j
          by_cases hj : j = k
          · subst hj; simp
          · have hnot : ¬ (k ≤ j ∧ j < k + 1) := by omega
            simp [hj, hnot]
    obtain ⟨m1, hwb, hnb, hne, hbid⟩ := hwb
    refine ⟨m1, ?_, hnb, hne, hbid⟩
    unfold writeVal
    simp only [CTy.unqual, CTy.intKind?, CTy.isConst, bind, Option.bind, hb,
      show IntKind.i8.align = 1 from rfl, Mem.isAligned, hk_off, Int.toNat_natCast,
      show (0 : Int) ≤ (k : Int) by omega, show (1 : Nat) > 0 by decide, Nat.mod_one,
      decide_true, beq_self_eq_true, Bool.and_self, guard, ↓reduceIte, pure, Pure.pure,
      Bool.not_false, valAsInt?, IntKind.signed, hv32, henc_val v hlo hhi, ← hbv, hwb]
  cases iv with
  | expr e =>
    cases e with
    | lit v ik _ _ _ =>
      cases ik <;> try (simp only [initI8Byte?] at hbyte; cases hbyte)
      simp only [initI8Byte?] at hbyte
      split at hbyte
      · rename_i hbounds
        injection hbyte with hbv
        obtain ⟨m1, hw, hnb, hne, hbid⟩ := hwrite_byte v hbounds.1 hbounds.2 hbv.symm
        refine ⟨m1, ?_, hnb, hne, hbid⟩
        unfold writeInitVal
        simp only [CTy.stripConst, evalConstExpr, ofIntCast, bind, Option.bind, Option.map, hw]
      · cases hbyte
    | unary op e1 =>
      cases op <;> try (simp only [initI8Byte?] at hbyte; cases hbyte)
      cases e1 <;> try (simp only [initI8Byte?] at hbyte; cases hbyte)
      rename_i v ik _ _ _
      cases ik <;> try (simp only [initI8Byte?] at hbyte; cases hbyte)
      simp only [initI8Byte?] at hbyte
      split at hbyte
      · rename_i hbounds
        injection hbyte with hbv
        have hv32 := htoInt32 v hbounds.2.2.1 hbounds.2.2.2
        have hneg : evalUnary .neg (ofIntCast .i32 v) = some (.int .i32 (BitVec.ofInt IntKind.i32.bits (-v)), .int .i32) := by
          unfold evalUnary ofIntCast ofIntExact
          simp only [valAsInt?, IntKind.signed, ↓reduceIte, hv32, bind, Option.bind, pure, Pure.pure]
          have hrange : IntKind.i32.inRange (-v) = true := by
            simp only [IntKind.inRange, IntKind.minVal, IntKind.maxVal, IntKind.signed, IntKind.bits,
              ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq]
            omega
          change (if IntKind.i32.inRange (-v) = true then some (Val.int .i32 (BitVec.ofInt IntKind.i32.bits (-v))) else none) >>=
            (fun rv => some (rv, CTy.int .i32)) = some (Val.int .i32 (BitVec.ofInt IntKind.i32.bits (-v)), CTy.int .i32)
          rw [hrange]; rfl
        obtain ⟨m1, hw, hnb, hne, hbid⟩ := hwrite_byte (-v) hbounds.1 hbounds.2.1 hbv.symm
        refine ⟨m1, ?_, hnb, hne, hbid⟩
        unfold writeInitVal
        simp only [CTy.stripConst, evalConstExpr, bind, Option.bind, pure, Pure.pure, hneg, Option.map, hw]
      · cases hbyte
    | _ => simp [initI8Byte?] at hbyte
  | _ => simp [initI8Byte?] at hbyte

private theorem writeInitList_i8 (prog : Prog) (env : Env) (str : Nat → UInt64)
    (bid : BlockId) (ns : Nat) :
    ∀ (xs : List InitVal) (bs : List UInt8) (idx : Nat) (m : Mem) (blk : Block),
      xs.mapM initI8Byte? = some bs →
      idx + bs.length ≤ 256 →
      m.blocks bid = some blk →
      blk.size = 256 →
      blk.perm = .rw →
      ∃ m', writeInitList prog env m str bid 0 (.const_ i8sTy) idx xs ns = some (m', ns) ∧
        m'.nextBlock = m.nextBlock ∧
        (∀ x, x ≠ bid → m'.blocks x = m.blocks x) ∧
        m'.blocks bid = some { blk with bytes := fun j =>
          if idx ≤ j ∧ j < idx + bs.length then .byte (bs[j - idx]?.getD 0) else blk.bytes j }
  | [], bs, idx, m, blk, hmap, _, hb, _, _ => by
    simp only [List.mapM, List.mapM.loop, List.reverse_nil, pure, Pure.pure, Option.some.injEq] at hmap
    subst hmap
    refine ⟨m, rfl, rfl, fun _ _ => rfl, ?_⟩
    rw [hb]; congr 1
    cases blk; simp only [Block.mk.injEq, true_and]
    funext j
    simp only [List.length_nil, Nat.add_zero]
    split
    · omega
    · rfl
  | iv :: rest, bs, idx, m, blk, hmap, hlen, hb, hsz, hperm => by
    rw [List.mapM_cons] at hmap
    cases hb1 : initI8Byte? iv with
    | none => rw [hb1] at hmap; cases hmap
    | some b0 =>
      rw [hb1] at hmap
      simp only [bind, Option.bind] at hmap
      cases hrest : rest.mapM initI8Byte? with
      | none => rw [hrest] at hmap; cases hmap
      | some bs' =>
        rw [hrest] at hmap
        simp only [pure, Pure.pure, Option.some.injEq] at hmap
        subst hmap
        have hlen' : idx + 1 + bs'.length ≤ 256 := by simp only [List.length_cons] at hlen; omega
        have hidx_lt : idx < 256 := by omega
        have hmul1 : (0 : Int64).toInt + (idx : Int) * (sizeofTy prog.tags (.const_ i8sTy) : Int) = (idx : Int) := by
          have h1 : sizeofTy prog.tags (.const_ i8sTy) = 1 := by
            simp only [sizeofTy, sizeofAux, IntKind.bytes, IntKind.bits]
          rw [h1]; change (0 : Int) + (idx : Int) * 1 = (idx : Int); omega
        obtain ⟨m1, hw1, hnb1, hne1, hb1_m⟩ :=
          writeInitVal_i8_elem prog env m str bid idx iv b0 ns blk hb hsz hperm hidx_lt hb1
        let blk1 := { blk with bytes := fun j => if j = idx then .byte b0 else blk.bytes j }
        obtain ⟨m2, hw2, hnb2, hne2, hb2_m⟩ :=
          writeInitList_i8 prog env str bid ns rest bs' (idx + 1) m1 blk1 hrest hlen' hb1_m hsz hperm
        refine ⟨m2, ?_, hnb2.trans hnb1, fun x hx => (hne2 x hx).trans (hne1 x hx), ?_⟩
        · unfold writeInitList
          simp only [bind, Option.bind, hmul1, hw1, hw2]
        · rw [hb2_m]
          congr 1
          simp only [blk1, Block.mk.injEq, true_and]
          funext j
          by_cases hj : j = idx
          · subst j
            have h1 : ¬ (idx + 1 ≤ idx ∧ idx < idx + 1 + bs'.length) := by omega
            have h2 : idx ≤ idx ∧ idx < idx + (b0 :: bs').length := by simp
            simp only [h1, h2, and_self, ↓reduceIte, Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
          · by_cases hin : idx + 1 ≤ j ∧ j < idx + 1 + bs'.length
            · have h2 : idx ≤ j ∧ j < idx + (b0 :: bs').length := by simp only [List.length_cons]; omega
              have hsub : j - idx = (j - (idx + 1)) + 1 := by omega
              simp only [hin, h2, and_self, ↓reduceIte, hsub, List.getElem?_cons_succ]
            · have h2 : ¬ (idx ≤ j ∧ j < idx + (b0 :: bs').length) := by simp only [List.length_cons]; omega
              simp only [hin, h2, hj, ↓reduceIte]

private theorem allocVarInit_list_i8_256 (prog : Prog) (env : Env) (m_pre : Mem)
    (gb str : Nat → UInt64) (idx ns : Nat) (d : VarDecl)
    (xs : List InitVal) (bs : List UInt8)
    (hty : resolveDeclTy d.ty d.init? = i8TblTy)
    (hinit : d.init? = some (.list xs))
    (hmap : xs.mapM initI8Byte? = some bs)
    (hlen : bs.length ≤ 256) :
    allocVarInit prog env m_pre gb str idx ns d =
      some (m_pre.nextBlock, i8TblTy, tblMem m_pre (gb idx) (fun i => bs[i]?.getD 0), ns) := by
  have hsz : max 1 (sizeofTy prog.tags i8TblTy) = 256 := by
    simp only [sizeofTy, sizeofAux, IntKind.bytes, IntKind.bits]; rfl
  have hal : max 1 (alignofTy prog.tags i8TblTy) = 1 := by
    simp only [alignofTy, alignofAux, IntKind.align, IntKind.bytes, IntKind.bits]; rfl
  unfold allocVarInit
  dsimp only
  rw [hty, hsz, hal]
  let bid := m_pre.nextBlock
  let m_raw := (m_pre.alloc 256 1 .rw .global (gb idx) (fun _ => .byte 0)
    (by decide) (by decide) (Nat.mod_one _)).2
  have halloc : allocChecked m_pre 256 1 .rw .global (gb idx) (fun _ => .byte 0) = some (bid, m_raw) := by
    unfold allocChecked
    simp only [show (256 : Nat) < ptrDiffLimit by decide, show (0 : Nat) < 1 by decide,
      Nat.mod_one, ↓reduceDIte]
    rfl
  rw [halloc]
  dsimp only [bind, Option.bind]
  rw [hinit]
  let blk_zero : Block :=
    { size := 256, align := 1, perm := .rw, kind := .global, baseAddr := gb idx,
      bytes := fun _ => .byte 0, sizeLt := by decide, alignPos := by decide,
      baseAligned := Nat.mod_one _ }
  have hraw_bid : m_raw.blocks bid = some blk_zero := by
    show (if bid == m_pre.nextBlock then some blk_zero else m_pre.blocks bid) = some blk_zero
    simp [bid]
  obtain ⟨m_rw, hwlist, hnb_rw, hne_rw, hbid_rw⟩ :=
    writeInitList_i8 prog env str bid ns xs bs 0 m_raw blk_zero hmap (by omega) hraw_bid rfl rfl
  have hwi : writeInitVal prog env m_raw str bid 0 i8TblTy (.list xs) ns = some (m_rw, ns) := by
    unfold writeInitVal
    exact hwlist
  dsimp only
  rw [hwi]
  dsimp only [CTy.isReadOnly, pure, Pure.pure]
  congr 1
  simp only [Prod.mk.injEq, true_and, and_true, ↓reduceIte]
  refine ⟨rfl, ?_⟩
  apply mem_eq_of
  · intro x
    by_cases hx : x = bid
    · subst hx
      simp only [beq_self_eq_true, ↓reduceIte, hbid_rw, Option.map_some]
      have h_ro : (tblMem m_pre (gb idx) (fun i => bs[i]?.getD 0)).blocks bid =
          some { blk_zero with perm := .ro, bytes := fun i => if i < 256 then .byte (bs[i]?.getD 0) else .byte 0 } := by
        show (if bid == m_pre.nextBlock then _ else m_pre.blocks bid) = _
        simp [bid, blk_zero]
      rw [h_ro]
      congr 1
      simp only [blk_zero, Block.mk.injEq, true_and]
      funext j
      by_cases hj : j < bs.length
      · have hj256 : j < 256 := by omega
        simp [hj, hj256]
      · by_cases hj256 : j < 256 <;> simp [hj, hj256]
    · have hxf : (x == bid) = false := beq_false_of_ne hx
      have hxraw : m_raw.blocks x = m_pre.blocks x := by
        show (if x == m_pre.nextBlock then _ else m_pre.blocks x) = _; simp [show (x == m_pre.nextBlock) = false from hxf]
      have hxro : (tblMem m_pre (gb idx) (fun i => bs[i]?.getD 0)).blocks x = m_pre.blocks x := by
        show (if x == m_pre.nextBlock then _ else m_pre.blocks x) = _; simp [show (x == m_pre.nextBlock) = false from hxf]
      simp only [hxf, Bool.false_eq_true, ↓reduceIte, hne_rw x hx, hxraw, hxro]
  · exact hnb_rw

private def versionMem (e g s : UInt64) (he : e.toNat % 4 = 0) (hg : g.toNat % 8 = 0) : Mem := Id.run do
  let m := objectMem (errnoMem e he) g hg
  let m := (m.writeBytes 1 0 (Mem.encodeInt .i32 1)).get (by rfl)
  let m := (m.writeBytes 1 4 (Mem.encodeInt .i32 0x01135a)).get (by rfl)
  let m := stringMem m s
  return (m.writeBytes 1 8 (Mem.encodePtr 2 0)).get (by rfl)

private def memDefaultMem (e g0 g1 s : UInt64) (he : e.toNat % 4 = 0)
    (hg0 : g0.toNat % 8 = 0) (hg1 : g1.toNat % 8 = 0) : Mem := Id.run do
  let m := memDefaultObjMem (versionMem e g0 s he hg0) g1 hg1
  let m := (m.writeBytes 3 0 Mem.encodeNull).get (by rfl)
  let m := (m.writeBytes 3 8 (Mem.encodeFnPtr "default_malloc")).get (by rfl)
  let m := (m.writeBytes 3 16 (Mem.encodeFnPtr "default_free")).get (by rfl)
  let m := (m.writeBytes 3 24 (Mem.encodeFnPtr "default_calloc")).get (by rfl)
  return (m.writeBytes 3 32 (Mem.encodeFnPtr "default_realloc")).get (by rfl)

private def inibufMem (e g0 g1 g2 s : UInt64) (he : e.toNat % 4 = 0)
    (hg0 : g0.toNat % 8 = 0) (hg1 : g1.toNat % 8 = 0) : Mem :=
  markRo (inibufRawMem (memDefaultMem e g0 g1 s he hg0 hg1) g2) 4

private def downcaseMem (e : UInt64) (gb : Nat → UInt64) (s : UInt64) (he : e.toNat % 4 = 0)
    (hg0 : (gb 0).toNat % 8 = 0) (hg1 : (gb 1).toNat % 8 = 0) : Mem :=
  tblMem (inibufMem e (gb 0) (gb 1) (gb 2) s he hg0 hg1) (gb 3) downcaseByte

private def initMem (e : UInt64) (gb : Nat → UInt64) (s : UInt64) (he : e.toNat % 4 = 0)
    (hg0 : (gb 0).toNat % 8 = 0) (hg1 : (gb 1).toNat % 8 = 0) : Mem :=
  let m5 := downcaseMem e gb s he hg0 hg1
  let m6 := tblMem m5 (gb 4) validAuthByte
  let m7 := tblMem m6 (gb 5) validTokenByte
  let m8 := tblMem m7 (gb 6) validPathByte
  let m9 := tblMem m8 (gb 7) validHdNameByte
  tblMem m9 (gb 8) validHdValByte

private abbrev versionEnv : Env := [("version", 1, versionTy), ("errno", 0, .int .i32)]
private abbrev memEnv : Env := [("mem_default", 3, memTy), ("version", 1, versionTy), ("errno", 0, .int .i32)]
private abbrev bufEnv : Env := [("inibuf", 4, inibufTy), ("mem_default", 3, memTy), ("version", 1, versionTy), ("errno", 0, .int .i32)]
private abbrev strEnv : Env := [("nghttp3_downcase_tbl", 5, downcaseTblTy), ("inibuf", 4, inibufTy), ("mem_default", 3, memTy), ("version", 1, versionTy), ("errno", 0, .int .i32)]
private abbrev authEnv : Env := ("VALID_AUTHORITY_CHARS", 6, i8TblTy) :: strEnv
private abbrev tokenEnv : Env := ("VALID_TOKEN_CHARS", 7, i8TblTy) :: authEnv
private abbrev pathEnv : Env := ("VALID_PATH_CHARS", 8, i8TblTy) :: tokenEnv
private abbrev hdNameEnv : Env := ("VALID_HD_NAME_CHARS", 9, i8TblTy) :: pathEnv
private abbrev initEnv : Env := ("VALID_HD_VALUE_CHARS", 10, i8TblTy) :: hdNameEnv

private theorem lookup_empty_foldl (acc : List (String × Env)) (fns : List FnDef)
    (hacc : ∀ k, (acc.lookup k).getD [] = []) (k : String) :
    ((fns.foldl (fun a f => (f.name, ([] : Env)) :: a) acc).lookup k).getD [] = [] := by
  induction fns generalizing acc with
  | nil => exact hacc k
  | cons f fs ih =>
    apply ih ((f.name, []) :: acc)
    intro x
    simp only [List.lookup]
    split
    · rfl
    · exact hacc x

private theorem initStatics_all_empty (sb str : Nat → UInt64) (p : Prog) (gEnv : Env)
    (ni nStr : Nat) (m : Mem) (acc : List (String × Env)) (fns : List FnDef)
    (h : ∀ f ∈ fns, collectFnStatics f.body = []) :
    initProg.initStatics sb str p gEnv ni nStr m acc fns =
      some (fns.foldl (fun a f => (f.name, []) :: a) acc, m) := by
  induction fns generalizing acc with
  | nil => rfl
  | cons f fs ih =>
    simp only [initProg.initStatics, h f (List.Mem.head _), List.foldlM_nil, bind, Option.bind, pure, Pure.pure]
    exact ih ((f.name, []) :: acc) (fun g hg => h g (List.Mem.tail _ hg))

private abbrev linked : Prog := { baseProg with globalEnv := initEnv }

mutual
private def stmtNoStatic : CStmt → Bool
  | .decl d => !d.isStatic
  | .decls ds => ds.all (!·.isStatic)
  | .block ss => stmtsNoStatic ss
  | .ifStmt _ t f? => stmtNoStatic t && match f? with | some f => stmtNoStatic f | none => true
  | .whileStmt _ b | .doWhileStmt b _ | .forStmt _ _ _ b | .switchStmt _ b
  | .caseStmt _ b | .defaultStmt b | .labelStmt _ b => stmtNoStatic b
  | _ => true
private def stmtsNoStatic : List CStmt → Bool
  | [] => true
  | s :: ss => stmtNoStatic s && stmtsNoStatic ss
end

private theorem filter_empty_of_all_not {α : Type} (p : α → Bool) :
    ∀ xs : List α, xs.all (!p ·) = true → xs.filter p = []
  | [], _ => rfl
  | x :: xs, h => by
    simp only [List.all_cons, Bool.and_eq_true, Bool.not_eq_true'] at h
    simp only [List.filter_cons, h.1, Bool.false_eq_true, ↓reduceIte]
    exact filter_empty_of_all_not p xs h.2

mutual
private theorem stmtNoStatic_sound : ∀ s : CStmt, stmtNoStatic s = true → collectFnStatics s = []
  | .decl d, h => by
    simp only [stmtNoStatic, Bool.not_eq_true'] at h
    simp [collectFnStatics, h]
  | .decls ds, h => by
    simp only [stmtNoStatic] at h
    rw [collectFnStatics]
    exact filter_empty_of_all_not _ ds h
  | .block ss, h => by
    simp only [stmtNoStatic] at h
    rw [collectFnStatics]
    exact stmtsNoStatic_sound ss h
  | .ifStmt _ t f?, h => by
    cases f? with
    | none =>
      simp only [stmtNoStatic, Bool.and_true] at h
      rw [collectFnStatics, stmtNoStatic_sound t h]; rfl
    | some f =>
      simp only [stmtNoStatic, Bool.and_eq_true] at h
      rw [collectFnStatics, stmtNoStatic_sound t h.1]
      exact stmtNoStatic_sound f h.2
  | .whileStmt _ b, h | .doWhileStmt b _, h | .forStmt _ _ _ b, h | .switchStmt _ b, h
  | .caseStmt _ b, h | .defaultStmt b, h | .labelStmt _ b, h => by
    simp only [stmtNoStatic] at h
    rw [collectFnStatics]
    exact stmtNoStatic_sound b h
  | .nop, _ | .expr _, _ | .breakStmt, _ | .continueStmt, _ | .gotoStmt _, _ | .returnStmt _, _
  | .fallthrough, _ | .asmStmt _ _ _ _, _ => by
    simp [collectFnStatics]

private theorem stmtsNoStatic_sound : ∀ ss : List CStmt, stmtsNoStatic ss = true → ss.flatMap collectFnStatics = []
  | [], _ => rfl
  | s :: ss, h => by
    simp only [stmtsNoStatic, Bool.and_eq_true] at h
    simp [List.flatMap_cons, stmtNoStatic_sound s h.1, stmtsNoStatic_sound ss h.2]
end

set_option maxHeartbeats 2000000 in
private theorem contracted_no_statics :
    ∀ f ∈ (linkedFiles.flatMap (·.items)).filterMap
      (fun | .fnDef g => some g | _ => none), collectFnStatics f.body = [] := by
  intro f hf
  apply stmtNoStatic_sound
  exact (List.all_eq_true (p := fun g : FnDef => stmtNoStatic g.body)).mp (by decide) f hf

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

private theorem init_eq (gb sb str : Nat → UInt64) (eb : UInt64) :
    initProg Nghttp3.contractedFiles gb sb str eb =
      if he : eb.toNat % 4 = 0 then
        if hg0 : (gb 0).toNat % 8 = 0 then
          if hg1 : (gb 1).toNat % 8 = 0 then some
            (linked, initEnv, initMem eb gb (str 0) he hg0 hg1, {errnoBlk := 0})
          else none
        else none
      else none := by
  conv =>
    lhs
    unfold initProg
    rw [baseProg_eq, linkedFiles_eq]
    dsimp only
    arg 1
    change (if h : eb.toNat % 4 = 0 then some (0, errnoMem eb h) else none)
  split
  · rename_i he
    conv =>
      lhs
      change (initProg.initGlobs gb str baseProg 0 0 [("errno", 0, .int .i32)]
        (errnoMem eb he) baseProg.globals >>= _)
      arg 1
      change (do
        let (b, ty, m, ns) ← allocVarInit baseProg [("errno", 0, .int .i32)]
          (errnoMem eb he) gb str 0 0 versionTU_global_version
        let (b2, ty2, m2, ns2) ← allocVarInit baseProg ((versionTU_global_version.name, b, ty) :: [("errno", 0, .int .i32)])
          m gb str 1 ns memTU_global_mem_default
        let (b3, ty3, m3, ns3) ← allocVarInit baseProg ((memTU_global_mem_default.name, b2, ty2) :: (versionTU_global_version.name, b, ty) :: [("errno", 0, .int .i32)])
          m2 gb str 2 ns2 bufTU_global_inibuf
        let (b4, ty4, m4, ns4) ← allocVarInit baseProg ((bufTU_global_inibuf.name, b3, ty3) :: (memTU_global_mem_default.name, b2, ty2) :: (versionTU_global_version.name, b, ty) :: [("errno", 0, .int .i32)])
          m3 gb str 3 ns3 strTU_global_nghttp3_downcase_tbl
        let (b5, ty5, m5, ns5) ← allocVarInit baseProg (httpScope ++ ((strTU_global_nghttp3_downcase_tbl.name, b4, ty4) :: (bufTU_global_inibuf.name, b3, ty3) :: (memTU_global_mem_default.name, b2, ty2) :: (versionTU_global_version.name, b, ty) :: [("errno", 0, .int .i32)]))
          m4 gb str 4 ns4 httpTU_global_VALID_AUTHORITY_CHARS
        let (b6, ty6, m6, ns6) ← allocVarInit baseProg (httpScope ++ ((httpTU_global_VALID_AUTHORITY_CHARS.name, b5, ty5) :: (strTU_global_nghttp3_downcase_tbl.name, b4, ty4) :: (bufTU_global_inibuf.name, b3, ty3) :: (memTU_global_mem_default.name, b2, ty2) :: (versionTU_global_version.name, b, ty) :: [("errno", 0, .int .i32)]))
          m5 gb str 5 ns5 httpTU_global_VALID_TOKEN_CHARS
        let (b7, ty7, m7, ns7) ← allocVarInit baseProg (httpScope ++ ((httpTU_global_VALID_TOKEN_CHARS.name, b6, ty6) :: (httpTU_global_VALID_AUTHORITY_CHARS.name, b5, ty5) :: (strTU_global_nghttp3_downcase_tbl.name, b4, ty4) :: (bufTU_global_inibuf.name, b3, ty3) :: (memTU_global_mem_default.name, b2, ty2) :: (versionTU_global_version.name, b, ty) :: [("errno", 0, .int .i32)]))
          m6 gb str 6 ns6 httpTU_global_VALID_PATH_CHARS
        let (b8, ty8, m8, ns8) ← allocVarInit baseProg (httpScope ++ ((httpTU_global_VALID_PATH_CHARS.name, b7, ty7) :: (httpTU_global_VALID_TOKEN_CHARS.name, b6, ty6) :: (httpTU_global_VALID_AUTHORITY_CHARS.name, b5, ty5) :: (strTU_global_nghttp3_downcase_tbl.name, b4, ty4) :: (bufTU_global_inibuf.name, b3, ty3) :: (memTU_global_mem_default.name, b2, ty2) :: (versionTU_global_version.name, b, ty) :: [("errno", 0, .int .i32)]))
          m7 gb str 7 ns7 httpTU_global_VALID_HD_NAME_CHARS
        let (b9, ty9, m9, ns9) ← allocVarInit baseProg (httpScope ++ ((httpTU_global_VALID_HD_NAME_CHARS.name, b8, ty8) :: (httpTU_global_VALID_PATH_CHARS.name, b7, ty7) :: (httpTU_global_VALID_TOKEN_CHARS.name, b6, ty6) :: (httpTU_global_VALID_AUTHORITY_CHARS.name, b5, ty5) :: (strTU_global_nghttp3_downcase_tbl.name, b4, ty4) :: (bufTU_global_inibuf.name, b3, ty3) :: (memTU_global_mem_default.name, b2, ty2) :: (versionTU_global_version.name, b, ty) :: [("errno", 0, .int .i32)]))
          m8 gb str 8 ns8 httpTU_global_VALID_HD_VALUE_CHARS
        pure ((httpTU_global_VALID_HD_VALUE_CHARS.name, b9, ty9) :: (httpTU_global_VALID_HD_NAME_CHARS.name, b8, ty8) :: (httpTU_global_VALID_PATH_CHARS.name, b7, ty7) :: (httpTU_global_VALID_TOKEN_CHARS.name, b6, ty6) :: (httpTU_global_VALID_AUTHORITY_CHARS.name, b5, ty5) :: (strTU_global_nghttp3_downcase_tbl.name, b4, ty4) :: (bufTU_global_inibuf.name, b3, ty3) :: (memTU_global_mem_default.name, b2, ty2) :: (versionTU_global_version.name, b, ty) :: [("errno", 0, .int .i32)], m9, ns9))
      arg 1
      unfold allocVarInit
      dsimp only
      arg 1
      rw [object_size, object_align]
      change (if h : (gb 0).toNat % 8 = 0 then some (1, objectMem (errnoMem eb he) (gb 0) h) else none)
    split
    · rename_i hg0
      let m := objectMem (errnoMem eb he) (gb 0) hg0
      let m1 := (m.writeBytes 1 0 (Mem.encodeInt .i32 1)).get (by rfl)
      let m2 := (m1.writeBytes 1 4 (Mem.encodeInt .i32 0x01135a)).get (by rfl)
      let m3 := stringMem m2 (str 0)
      have age : writeVal m 1 0 (.int .i32) (.int .i32 1) = some m1 := by
        change ((guard (decide ((gb 0).toNat % 4 == 0)) : Option Unit) >>= _) = _
        simp [show (gb 0).toNat % 4 = 0 by omega]
        <;> rfl
      have num : writeVal m1 1 4 (.int .i32) (.int .i32 0x01135a) = some m2 := by
        change ((guard (decide (((gb 0).toNat + 4) % 4 == 0)) : Option Unit) >>= _) = _
        simp [show ((gb 0).toNat + 4) % 4 = 0 by omega]
        <;> rfl
      have ptr : writeVal m3 1 8 (.ptr (.const_ (.int .i8))) (.ptr 2 0) = some (versionMem eb (gb 0) (str 0) he hg0) := by
        change ((guard (decide (((gb 0).toNat + 8) % 8 == 0)) : Option Unit) >>= _) = _
        simp [show ((gb 0).toNat + 8) % 8 = 0 by omega]
        <;> rfl
      have lit : evalConstExpr baseProg [("errno", 0, .int .i32)] m2 str 0 (.strLit "1.19.90") =
          some (.ptr 2 0, .ptr (.const_ (.int .i8)), m3, 1) := by
        unfold evalConstExpr
        conv =>
          lhs
          arg 1
          change (if _h : (str 0).toNat % 1 = 0 then some (2, stringMem m2 (str 0)) else none)
          rw [dite_eq_left (Nat.mod_one _)]
        rfl
      have hwrite : writeInitVal baseProg [("errno", 0, .int .i32)] m str 1 0 versionTy
          versionInit 0 = some (versionMem eb (gb 0) (str 0) he hg0, 1) := by
        change writeInitVal _ _ _ _ _ _ _ (.list _) _ = _
        rw [writeInitVal.eq_6 _ _ _ _ _ _ versionTy _ _ "nghttp3_info" rfl,
          show baseProg.tags.lookup "nghttp3_info" = some (.structDef fields) from rfl]
        simp only [writeInitFields, nextInitMember, alignofTy, alignofAux, sizeofTy, sizeofAux,
          alignUp, IntKind.align, IntKind.bytes, IntKind.bits, bind, Option.bind]
        simp only [show max 1 (32 / 8) = 4 from rfl, show max 1 8 = 8 from rfl,
          show (32 : Nat) / 8 = 4 from rfl]
        simp only [writeInitVal.eq_def, CTy.unqual, evalConstExpr.eq_2, CTy.stripConst,
          bind, Option.bind, Option.map]
        rw (config := {transparency := .all}) [age]
        dsimp only
        rw (config := {transparency := .all}) [num]
        dsimp only
        rw [lit]
        dsimp only
        rw (config := {transparency := .all}) [ptr]
      conv =>
        lhs
        arg 1
        arg 1
        dsimp only [bind, Option.bind, pure, Pure.pure, versionTU_global_version, resolveDeclTy]
        rw (config := {transparency := .all}) [hwrite]
        dsimp only
      conv =>
        lhs
        arg 1
        change (allocVarInit baseProg versionEnv (versionMem eb (gb 0) (str 0) he hg0) gb str 1 1 memTU_global_mem_default >>= _)
        arg 1
        unfold allocVarInit
        dsimp only
        arg 1
        rw [mem_object_size, mem_object_align]
        change (if h : (gb 1).toNat % 8 = 0 then some (3, memDefaultObjMem (versionMem eb (gb 0) (str 0) he hg0) (gb 1) h) else none)
      split
      · rename_i hg1
        let mm0 := memDefaultObjMem (versionMem eb (gb 0) (str 0) he hg0) (gb 1) hg1
        let mm1 := (mm0.writeBytes 3 0 Mem.encodeNull).get (by rfl)
        let mm2 := (mm1.writeBytes 3 8 (Mem.encodeFnPtr "default_malloc")).get (by rfl)
        let mm3 := (mm2.writeBytes 3 16 (Mem.encodeFnPtr "default_free")).get (by rfl)
        let mm4 := (mm3.writeBytes 3 24 (Mem.encodeFnPtr "default_calloc")).get (by rfl)
        have hnull : writeVal mm0 3 0 (.ptr .void) .null = some mm1 := by
          change ((guard (decide ((gb 1).toNat % 8 == 0)) : Option Unit) >>= _) = _
          simp [show (gb 1).toNat % 8 = 0 by omega]
          <;> rfl
        have hm_fn : writeVal mm1 3 8 (.typedef "nghttp3_malloc" (.fnPtr (.ptr .void) [sizeTy, .ptr .void] false))
            (.fnPtr "default_malloc") = some mm2 := by
          change ((guard (decide (((gb 1).toNat + 8) % 8 == 0)) : Option Unit) >>= _) = _
          simp [show ((gb 1).toNat + 8) % 8 = 0 by omega]
          <;> rfl
        have hf_fn : writeVal mm2 3 16 (.typedef "nghttp3_free" (.fnPtr .void [.ptr .void, .ptr .void] false))
            (.fnPtr "default_free") = some mm3 := by
          change ((guard (decide (((gb 1).toNat + 16) % 8 == 0)) : Option Unit) >>= _) = _
          simp [show ((gb 1).toNat + 16) % 8 = 0 by omega]
          <;> rfl
        have hc_fn : writeVal mm3 3 24 (.typedef "nghttp3_calloc" (.fnPtr (.ptr .void) [sizeTy, sizeTy, .ptr .void] false))
            (.fnPtr "default_calloc") = some mm4 := by
          change ((guard (decide (((gb 1).toNat + 24) % 8 == 0)) : Option Unit) >>= _) = _
          simp [show ((gb 1).toNat + 24) % 8 = 0 by omega]
          <;> rfl
        have hr_fn : writeVal mm4 3 32 (.typedef "nghttp3_realloc" (.fnPtr (.ptr .void) [.ptr .void, sizeTy, .ptr .void] false))
            (.fnPtr "default_realloc") = some (memDefaultMem eb (gb 0) (gb 1) (str 0) he hg0 hg1) := by
          change ((guard (decide (((gb 1).toNat + 32) % 8 == 0)) : Option Unit) >>= _) = _
          simp [show ((gb 1).toNat + 32) % 8 = 0 by omega]
          <;> rfl
        have he0 : evalConstExpr baseProg versionEnv mm0 str 1
            (.paren (.cast (.ptr .void) (.lit 0))) =
            some (.null, .ptr .void, mm0, 1) := by
          unfold evalConstExpr; rfl
        have he1 : evalConstExpr baseProg versionEnv mm1 str 1 (.var "default_malloc") =
            some (.fnPtr "default_malloc", .fnPtr (.ptr .void) [sizeTy, .ptr .void] false, mm1, 1) := by
          unfold evalConstExpr; dsimp only [versionEnv, List.lookup]; rw [baseProg_enumConst_none _ (by decide)]; rfl
        have he2 : evalConstExpr baseProg versionEnv mm2 str 1 (.var "default_free") =
            some (.fnPtr "default_free", .fnPtr .void [.ptr .void, .ptr .void] false, mm2, 1) := by
          unfold evalConstExpr; dsimp only [versionEnv, List.lookup]; rw [baseProg_enumConst_none _ (by decide)]; rfl
        have he3 : evalConstExpr baseProg versionEnv mm3 str 1 (.var "default_calloc") =
            some (.fnPtr "default_calloc", .fnPtr (.ptr .void) [sizeTy, sizeTy, .ptr .void] false, mm3, 1) := by
          unfold evalConstExpr; dsimp only [versionEnv, List.lookup]; rw [baseProg_enumConst_none _ (by decide)]; rfl
        have he4 : evalConstExpr baseProg versionEnv mm4 str 1 (.var "default_realloc") =
            some (.fnPtr "default_realloc", .fnPtr (.ptr .void) [.ptr .void, sizeTy, .ptr .void] false, mm4, 1) := by
          unfold evalConstExpr; dsimp only [versionEnv, List.lookup]; rw [baseProg_enumConst_none _ (by decide)]; rfl
        have hwriteMem : writeInitVal baseProg versionEnv mm0 str 3 0 memTy
            memDefaultInit 1 = some (memDefaultMem eb (gb 0) (gb 1) (str 0) he hg0 hg1, 1) := by
          change writeInitVal _ _ _ _ _ _ _ (.list _) _ = _
          rw [writeInitVal.eq_6 _ _ _ _ _ _ memTy _ _ "nghttp3_mem" rfl,
            show baseProg.tags.lookup "nghttp3_mem" = some (.structDef memFields) from rfl]
          simp only [writeInitFields, nextInitMember, alignofTy, alignofAux, sizeofTy, sizeofAux,
            alignUp, bind, Option.bind]
          simp only [show max 1 8 = 8 from rfl]
          simp only [writeInitVal.eq_def, CTy.stripConst, bind, Option.bind, Option.map]
          rw [he0]; dsimp only
          rw (config := {transparency := .all}) [hnull]; dsimp only
          rw [he1]; dsimp only
          rw (config := {transparency := .all}) [hm_fn]; dsimp only
          rw [he2]; dsimp only
          rw (config := {transparency := .all}) [hf_fn]; dsimp only
          rw [he3]; dsimp only
          rw (config := {transparency := .all}) [hc_fn]; dsimp only
          rw [he4]; dsimp only
          rw (config := {transparency := .all}) [hr_fn]
        conv =>
          lhs
          arg 1
          arg 1
          dsimp only [bind, Option.bind, pure, Pure.pure, memTU_global_mem_default, resolveDeclTy]
          rw (config := {transparency := .all}) [hwriteMem]
          dsimp only
        have hinibuf : allocVarInit baseProg memEnv (memDefaultMem eb (gb 0) (gb 1) (str 0) he hg0 hg1)
            gb str 2 1 bufTU_global_inibuf =
            some (4, inibufTy, inibufMem eb (gb 0) (gb 1) (gb 2) (str 0) he hg0 hg1, 1) := by
          unfold allocVarInit
          dsimp only
          rw [inibuf_object_size, inibuf_object_align]
          conv =>
            lhs
            arg 1
            change (if _h : (gb 2).toNat % 1 = 0 then some (4, inibufRawMem (memDefaultMem eb (gb 0) (gb 1) (str 0) he hg0 hg1) (gb 2)) else none)
            rw [dite_eq_left (Nat.mod_one _)]
          rfl
        conv =>
          lhs
          arg 1
          change (allocVarInit baseProg memEnv (memDefaultMem eb (gb 0) (gb 1) (str 0) he hg0 hg1) gb str 2 1 bufTU_global_inibuf >>= _)
          arg 1
          rw (config := {transparency := .all}) [hinibuf]
        conv =>
          lhs
          arg 1
          dsimp only [bind, Option.bind, bufTU_global_inibuf]
        have hdtbl : allocVarInit baseProg bufEnv (inibufMem eb (gb 0) (gb 1) (gb 2) (str 0) he hg0 hg1)
            gb str 3 1 strTU_global_nghttp3_downcase_tbl =
            some (5, downcaseTblTy, downcaseMem eb gb (str 0) he hg0 hg1, 1) :=
          allocVarInit_intSeq_256 baseProg bufEnv (inibufMem eb (gb 0) (gb 1) (gb 2) (str 0) he hg0 hg1)
            gb str 3 1 strTU_global_nghttp3_downcase_tbl .hex .u8 u8Ty strTU_vals_nghttp3_downcase_tbl downcaseByte
            rfl rfl rfl
            (by simp only [sizeofTy, sizeofAux, IntKind.bytes, IntKind.bits]; rfl)
            (by simp only [alignofTy, alignofAux, IntKind.align, IntKind.bytes, IntKind.bits]; rfl)
            rfl (by decide)
        conv =>
          lhs
          arg 1
          change (allocVarInit baseProg bufEnv (inibufMem eb (gb 0) (gb 1) (gb 2) (str 0) he hg0 hg1) gb str 3 1 strTU_global_nghttp3_downcase_tbl >>= _)
          arg 1
          rw (config := {transparency := .all}) [hdtbl]
        conv =>
          lhs
          arg 1
          dsimp only [bind, Option.bind, strTU_global_nghttp3_downcase_tbl]
        let m5 := downcaseMem eb gb (str 0) he hg0 hg1
        let m6 := tblMem m5 (gb 4) validAuthByte
        let m7 := tblMem m6 (gb 5) validTokenByte
        let m8 := tblMem m7 (gb 6) validPathByte
        let m9 := tblMem m8 (gb 7) validHdNameByte
        have hauth : allocVarInit baseProg (httpScope ++ strEnv) m5 gb str 4 1 httpTU_global_VALID_AUTHORITY_CHARS =
            some (6, i8TblTy, m6, 1) :=
          allocVarInit_list_i8_256 baseProg (httpScope ++ strEnv) m5 gb str 4 1 httpTU_global_VALID_AUTHORITY_CHARS
            _ validAuthBytes rfl rfl (by decide) (by decide)
        conv =>
          lhs
          arg 1
          change (allocVarInit baseProg (httpScope ++ strEnv) m5 gb str 4 1 httpTU_global_VALID_AUTHORITY_CHARS >>= _)
          arg 1
          rw (config := {transparency := .all}) [hauth]
        conv =>
          lhs
          arg 1
          dsimp only [bind, Option.bind, httpTU_global_VALID_AUTHORITY_CHARS]
        have htok : allocVarInit baseProg (httpScope ++ authEnv) m6 gb str 5 1 httpTU_global_VALID_TOKEN_CHARS =
            some (7, i8TblTy, m7, 1) :=
          allocVarInit_list_i8_256 baseProg (httpScope ++ authEnv) m6 gb str 5 1 httpTU_global_VALID_TOKEN_CHARS
            _ validTokenBytes rfl rfl (by decide) (by decide)
        conv =>
          lhs
          arg 1
          change (allocVarInit baseProg (httpScope ++ authEnv) m6 gb str 5 1 httpTU_global_VALID_TOKEN_CHARS >>= _)
          arg 1
          rw (config := {transparency := .all}) [htok]
        conv =>
          lhs
          arg 1
          dsimp only [bind, Option.bind, httpTU_global_VALID_TOKEN_CHARS]
        have hpath : allocVarInit baseProg (httpScope ++ tokenEnv) m7 gb str 6 1 httpTU_global_VALID_PATH_CHARS =
            some (8, i8TblTy, m8, 1) :=
          allocVarInit_intSeq_256 baseProg (httpScope ++ tokenEnv) m7 gb str 6 1 httpTU_global_VALID_PATH_CHARS
            .dec .i8 i8sTy httpTU_vals_VALID_PATH_CHARS validPathByte
            rfl rfl rfl
            (by simp only [sizeofTy, sizeofAux, IntKind.bytes, IntKind.bits]; rfl)
            (by simp only [alignofTy, alignofAux, IntKind.align, IntKind.bytes, IntKind.bits]; rfl)
            rfl (by decide)
        conv =>
          lhs
          arg 1
          change (allocVarInit baseProg (httpScope ++ tokenEnv) m7 gb str 6 1 httpTU_global_VALID_PATH_CHARS >>= _)
          arg 1
          rw (config := {transparency := .all}) [hpath]
        conv =>
          lhs
          arg 1
          dsimp only [bind, Option.bind, httpTU_global_VALID_PATH_CHARS]
        have hhdn : allocVarInit baseProg (httpScope ++ pathEnv) m8 gb str 7 1 httpTU_global_VALID_HD_NAME_CHARS =
            some (9, i8TblTy, m9, 1) :=
          allocVarInit_list_i8_256 baseProg (httpScope ++ pathEnv) m8 gb str 7 1 httpTU_global_VALID_HD_NAME_CHARS
            _ validHdNameBytes rfl rfl (by decide) (by decide)
        conv =>
          lhs
          arg 1
          change (allocVarInit baseProg (httpScope ++ pathEnv) m8 gb str 7 1 httpTU_global_VALID_HD_NAME_CHARS >>= _)
          arg 1
          rw (config := {transparency := .all}) [hhdn]
        conv =>
          lhs
          arg 1
          dsimp only [bind, Option.bind, httpTU_global_VALID_HD_NAME_CHARS]
        have hhdv : allocVarInit baseProg (httpScope ++ hdNameEnv) m9 gb str 8 1 httpTU_global_VALID_HD_VALUE_CHARS =
            some (10, i8TblTy, initMem eb gb (str 0) he hg0 hg1, 1) :=
          allocVarInit_intSeq_256 baseProg (httpScope ++ hdNameEnv) m9 gb str 8 1 httpTU_global_VALID_HD_VALUE_CHARS
            .dec .i8 i8sTy httpTU_vals_VALID_HD_VALUE_CHARS validHdValByte
            rfl rfl rfl
            (by simp only [sizeofTy, sizeofAux, IntKind.bytes, IntKind.bits]; rfl)
            (by simp only [alignofTy, alignofAux, IntKind.align, IntKind.bytes, IntKind.bits]; rfl)
            rfl (by decide)
        conv =>
          lhs
          arg 1
          change (allocVarInit baseProg (httpScope ++ hdNameEnv) m9 gb str 8 1 httpTU_global_VALID_HD_VALUE_CHARS >>= _)
          rw (config := {transparency := .all}) [hhdv]
          dsimp only [bind, Option.bind, pure, Pure.pure, httpTU_global_VALID_HD_VALUE_CHARS]
        dsimp only [bind, Option.bind, memTU_global_mem_default, versionTU_global_version,
          bufTU_global_inibuf, strTU_global_nghttp3_downcase_tbl,
          httpTU_global_VALID_AUTHORITY_CHARS, httpTU_global_VALID_TOKEN_CHARS,
          httpTU_global_VALID_PATH_CHARS, httpTU_global_VALID_HD_NAME_CHARS]
        rw [show ("VALID_HD_VALUE_CHARS", 10, i8TblTy) :: ("VALID_HD_NAME_CHARS", 9, i8TblTy) ::
          ("VALID_PATH_CHARS", 8, i8TblTy) :: ("VALID_TOKEN_CHARS", 7, i8TblTy) ::
          ("VALID_AUTHORITY_CHARS", 6, i8TblTy) :: ("nghttp3_downcase_tbl", 5, downcaseTblTy) ::
          ("inibuf", 4, inibufTy) :: ("mem_default", 3, memTy) :: ("version", 1, versionTy) ::
          [("errno", 0, .int .i32)] = initEnv from rfl]
        rw [initStatics_all_empty sb str baseProg initEnv 0 1 (initMem eb gb (str 0) he hg0 hg1) []]
        case h => exact contracted_no_statics
        simp only [pure, Pure.pure, Option.some.injEq, Prod.mk.injEq, linked, baseProg,
          and_true]
        congr 1
        funext k
        simp only [lookup_empty_foldl [] _ (fun _ => rfl), List.nil_append]
        exact (Linkage.bind_contractFnScope k initEnv []).trans (List.append_nil _)
      · rfl
    · rfl
  · rfl


theorem init_exists : ∃ gb sb str eb, (initProg Nghttp3.contractedFiles gb sb str eb).isSome := by
  refine ⟨fun _ => 4096, fun _ => 8192, fun _ => 12288, 16384, ?_⟩
  rw [init_eq]
  rfl

/-- Linkage and the readable version fields in a client memory retaining both library blocks. -/
theorem init_facts {gb sb str eb prog env m0 os0}
    (hi : initProg Nghttp3.contractedFiles gb sb str eb = some (prog, env, m0, os0)) :
    prog.fns "nghttp3_version" = some versionTU_fn_nghttp3_version ∧
    prog.fnProtos "nghttp3_version" = some (versionTU_fn_nghttp3_version.retTy, [.int .i32], false) ∧
    (prog.fnStatics "nghttp3_version" ++ prog.globalEnv).lookup "version" = some (1, versionTy) ∧
    ∀ m, GlobalsKept os0.errnoBlk m0 m → VersionInfo prog.tags m (.ptr 1 0) := by
  rw [init_eq] at hi
  split at hi <;> try contradiction
  rename_i he
  split at hi <;> try contradiction
  rename_i hg0
  split at hi <;> try contradiction
  rename_i hg1
  cases hi
  refine ⟨rfl, rfl, rfl, ?_⟩
  intro m kept
  let m0 := initMem eb gb (str 0) he hg0 hg1
  have hb : m.blocks 1 = m0.blocks 1 := kept 1 _ (by rfl) (by decide) rfl
  have hs : m.blocks 2 = m0.blocks 2 := kept 2 _ (by rfl) (by decide) rfl
  have layoutAge : fieldLayout? linked.tags (.structTy "nghttp3_info") "age" = some (0, .int .i32) := by
    simp [fieldLayout?, CTy.unqual, show linked.tags.lookup "nghttp3_info" = some (.structDef fields) from rfl,
      findStructField, fields, memberBit, CTy.bitWidth?, alignofTy, alignUp, IntKind.align, IntKind.bytes, IntKind.bits]
  have layoutNum : fieldLayout? linked.tags (.structTy "nghttp3_info") "version_num" = some (4, .int .i32) := by
    simp [fieldLayout?, CTy.unqual, show linked.tags.lookup "nghttp3_info" = some (.structDef fields) from rfl,
      findStructField, fields, memberBit, CTy.bitWidth?, alignofTy, sizeofTy, alignUp, IntKind.align, IntKind.bytes, IntKind.bits]
  have layoutStr : fieldLayout? linked.tags (.structTy "nghttp3_info") "version_str" = some (8, .ptr (.const_ (.int .i8))) := by
    simp [fieldLayout?, CTy.unqual, show linked.tags.lookup "nghttp3_info" = some (.structDef fields) from rfl,
      findStructField, fields, memberBit, CTy.bitWidth?, alignofTy, sizeofTy, alignUp, IntKind.align, IntKind.bytes, IntKind.bits]
  unfold VersionInfo
  simp only [readField?, layoutAge, layoutNum, layoutStr, bind, Option.bind]
  refine ⟨?_, ?_, 2, ?_, ?_⟩
  · unfold readVal
    simp only [CTy.unqual, CTy.intKind?, bind, Option.bind, Mem.readBytes, hb]
    change ((guard (decide ((gb 0).toNat % 4 == 0)) : Option Unit) >>= _) = _
    simp [show (gb 0).toNat % 4 = 0 by omega]
    <;> rfl
  · unfold readVal
    simp only [CTy.unqual, CTy.intKind?, bind, Option.bind, Mem.readBytes, hb]
    change ((guard (decide (((gb 0).toNat + 4) % 4 == 0)) : Option Unit) >>= _) = _
    simp [show ((gb 0).toNat + 4) % 4 = 0 by omega]
    <;> rfl
  · unfold readVal
    simp only [CTy.unqual, bind, Option.bind, Mem.readBytes, hb]
    change ((guard (decide (((gb 0).toNat + 8) % 8 == 0)) : Option Unit) >>= _) = _
    simp [show ((gb 0).toNat + 8) % 8 = 0 by omega]
    <;> rfl
  · unfold Mem.readBytes
    rw [hs]
    rfl

theorem debug_link {gb sb str eb prog env m0 os0}
    (hi : initProg Nghttp3.contractedFiles gb sb str eb = some (prog, env, m0, os0)) :
    prog.fns "nghttp3_set_debug_vprintf_callback" = some debugTU_fn_nghttp3_set_debug_vprintf_callback ∧
    prog.fnProtos "nghttp3_set_debug_vprintf_callback" = some
      (.void, debugTU_fn_nghttp3_set_debug_vprintf_callback.params.map (·.ty), false) := by
  rw [init_eq] at hi
  split at hi <;> try contradiction
  split at hi <;> try contradiction
  split at hi <;> try contradiction
  cases hi
  exact ⟨rfl, rfl⟩

theorem error_link {gb sb str eb prog env m0 os0}
    (hi : initProg Nghttp3.contractedFiles gb sb str eb = some (prog, env, m0, os0)) :
    prog.fns = baseProg.fns ∧ prog.fnProtos = baseProg.fnProtos := by
  rw [init_eq] at hi
  split at hi <;> try contradiction
  split at hi <;> try contradiction
  split at hi <;> try contradiction
  cases hi
  exact ⟨rfl, rfl⟩

theorem vec_link {gb sb str eb prog env m0 os0}
    (hi : initProg Nghttp3.contractedFiles gb sb str eb = some (prog, env, m0, os0)) :
    prog.fns "nghttp3_vec_len" = some vecTU_fn_nghttp3_vec_len ∧
    prog.fnProtos "nghttp3_vec_len" = some
      (vecTU_fn_nghttp3_vec_len.retTy, vecTU_fn_nghttp3_vec_len.params.map (·.ty), false) ∧
    sizeofTy prog.tags (.const_ (CTy.typedef "nghttp3_vec" (.structTy "nghttp3_vec"))) = 16 ∧
    fieldLayout? prog.tags (.const_ (CTy.typedef "nghttp3_vec" (.structTy "nghttp3_vec"))) "len" =
      some (8, CTy.typedef "size_t" (.int .u64)) := by
  rw [init_eq] at hi
  split at hi <;> try contradiction
  split at hi <;> try contradiction
  split at hi <;> try contradiction
  cases hi
  refine ⟨rfl, rfl, ?_, ?_⟩
  · simp only [sizeofTy, sizeofAux, sizeofStructFields, alignofAux,
      baseProg_tags_len,
      show linked.tags.lookup "nghttp3_vec" = some (.structDef vecFields) from rfl,
      alignUp, IntKind.bytes, IntKind.align, IntKind.bits]
    rfl
  · simp [fieldLayout?, CTy.unqual, show linked.tags.lookup "nghttp3_vec" = some (.structDef vecFields) from rfl,
      findStructField, vecFields, memberBit, CTy.bitWidth?, alignofTy, sizeofTy, alignUp,
      IntKind.align, IntKind.bytes, IntKind.bits]

theorem mem_init_facts {gb sb str eb prog env m0 os0}
    (hi : initProg Nghttp3.contractedFiles gb sb str eb = some (prog, env, m0, os0)) :
    prog.fns "nghttp3_mem_default" = some memTU_fn_nghttp3_mem_default ∧
    prog.fnProtos "nghttp3_mem_default" = some (memTU_fn_nghttp3_mem_default.retTy, [], false) ∧
    (prog.fnStatics "nghttp3_mem_default" ++ prog.globalEnv).lookup "mem_default" = some (3, memTy) ∧
    ∀ m, GlobalsKept os0.errnoBlk m0 m → DefaultMemInfo prog.tags m (.ptr 3 0) := by
  rw [init_eq] at hi
  split at hi <;> try contradiction
  rename_i he
  split at hi <;> try contradiction
  rename_i hg0
  split at hi <;> try contradiction
  rename_i hg1
  cases hi
  refine ⟨rfl, rfl, rfl, ?_⟩
  intro m kept
  let m0 := initMem eb gb (str 0) he hg0 hg1
  have hb : m.blocks 3 = m0.blocks 3 := kept 3 _ (by rfl) (by decide) rfl
  have l0 : fieldLayout? linked.tags (.structTy "nghttp3_mem") "user_data" = some (0, .ptr .void) := by
    simp [fieldLayout?, CTy.unqual, show linked.tags.lookup "nghttp3_mem" = some (.structDef memFields) from rfl,
      findStructField, memFields, memberBit, CTy.bitWidth?, alignofTy, alignUp]
  have l1 : fieldLayout? linked.tags (.structTy "nghttp3_mem") "malloc" =
      some (8, .typedef "nghttp3_malloc" (.fnPtr (.ptr .void) [sizeTy, .ptr .void] false)) := by
    simp [fieldLayout?, CTy.unqual, show linked.tags.lookup "nghttp3_mem" = some (.structDef memFields) from rfl,
      findStructField, memFields, memberBit, CTy.bitWidth?, alignofTy, sizeofTy, alignUp]
  have l2 : fieldLayout? linked.tags (.structTy "nghttp3_mem") "free" =
      some (16, .typedef "nghttp3_free" (.fnPtr .void [.ptr .void, .ptr .void] false)) := by
    simp [fieldLayout?, CTy.unqual, show linked.tags.lookup "nghttp3_mem" = some (.structDef memFields) from rfl,
      findStructField, memFields, memberBit, CTy.bitWidth?, alignofTy, sizeofTy, alignUp]
  have l3 : fieldLayout? linked.tags (.structTy "nghttp3_mem") "calloc" =
      some (24, .typedef "nghttp3_calloc" (.fnPtr (.ptr .void) [sizeTy, sizeTy, .ptr .void] false)) := by
    simp [fieldLayout?, CTy.unqual, show linked.tags.lookup "nghttp3_mem" = some (.structDef memFields) from rfl,
      findStructField, memFields, memberBit, CTy.bitWidth?, alignofTy, sizeofTy, alignUp]
  have l4 : fieldLayout? linked.tags (.structTy "nghttp3_mem") "realloc" =
      some (32, .typedef "nghttp3_realloc" (.fnPtr (.ptr .void) [.ptr .void, sizeTy, .ptr .void] false)) := by
    simp [fieldLayout?, CTy.unqual, show linked.tags.lookup "nghttp3_mem" = some (.structDef memFields) from rfl,
      findStructField, memFields, memberBit, CTy.bitWidth?, alignofTy, sizeofTy, alignUp]
  unfold DefaultMemInfo
  simp only [readField?, l0, l1, l2, l3, l4, bind, Option.bind]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold readVal
    simp only [CTy.unqual, bind, Option.bind, Mem.readBytes, hb]
    change ((guard (decide ((gb 1).toNat % 8 == 0)) : Option Unit) >>= _) = _
    simp [show (gb 1).toNat % 8 = 0 by omega]
    <;> rfl
  · unfold readVal
    simp only [CTy.unqual, bind, Option.bind, Mem.readBytes, hb]
    change ((guard (decide (((gb 1).toNat + 8) % 8 == 0)) : Option Unit) >>= _) = _
    simp [show ((gb 1).toNat + 8) % 8 = 0 by omega]
    <;> rfl
  · unfold readVal
    simp only [CTy.unqual, bind, Option.bind, Mem.readBytes, hb]
    change ((guard (decide (((gb 1).toNat + 16) % 8 == 0)) : Option Unit) >>= _) = _
    simp [show ((gb 1).toNat + 16) % 8 = 0 by omega]
    <;> rfl
  · unfold readVal
    simp only [CTy.unqual, bind, Option.bind, Mem.readBytes, hb]
    change ((guard (decide (((gb 1).toNat + 24) % 8 == 0)) : Option Unit) >>= _) = _
    simp [show ((gb 1).toNat + 24) % 8 = 0 by omega]
    <;> rfl
  · unfold readVal
    simp only [CTy.unqual, bind, Option.bind, Mem.readBytes, hb]
    change ((guard (decide (((gb 1).toNat + 32) % 8 == 0)) : Option Unit) >>= _) = _
    simp [show ((gb 1).toNat + 32) % 8 = 0 by omega]
    <;> rfl

theorem buf_init_facts {gb sb str eb prog env m0 os0}
    (hi : initProg Nghttp3.contractedFiles gb sb str eb = some (prog, env, m0, os0)) :
    (prog.fns "nghttp3_buf_init" = some bufTU_fn_nghttp3_buf_init ∧
     prog.fnProtos "nghttp3_buf_init" = some (bufTU_fn_nghttp3_buf_init.retTy, bufTU_fn_nghttp3_buf_init.params.map (·.ty), false) ∧
     prog.fns "nghttp3_buf_free" = some bufTU_fn_nghttp3_buf_free ∧
     prog.fnProtos "nghttp3_buf_free" = some (bufTU_fn_nghttp3_buf_free.retTy, bufTU_fn_nghttp3_buf_free.params.map (·.ty), false) ∧
     prog.fns "nghttp3_buf_left" = some bufTU_fn_nghttp3_buf_left ∧
     prog.fnProtos "nghttp3_buf_left" = some (bufTU_fn_nghttp3_buf_left.retTy, bufTU_fn_nghttp3_buf_left.params.map (·.ty), false) ∧
     prog.fns "nghttp3_buf_len" = some bufTU_fn_nghttp3_buf_len ∧
     prog.fnProtos "nghttp3_buf_len" = some (bufTU_fn_nghttp3_buf_len.retTy, bufTU_fn_nghttp3_buf_len.params.map (·.ty), false) ∧
     prog.fns "nghttp3_buf_reset" = some bufTU_fn_nghttp3_buf_reset ∧
     prog.fnProtos "nghttp3_buf_reset" = some (bufTU_fn_nghttp3_buf_reset.retTy, bufTU_fn_nghttp3_buf_reset.params.map (·.ty), false) ∧
     prog.fns "nghttp3_mem_free" = some memTU_fn_nghttp3_mem_free ∧
     prog.fnProtos "nghttp3_mem_free" = some (memTU_fn_nghttp3_mem_free.retTy, memTU_fn_nghttp3_mem_free.params.map (·.ty), false) ∧
     prog.fns "default_free" = some memTU_fn_default_free ∧
     prog.fnProtos "default_free" = some (memTU_fn_default_free.retTy, memTU_fn_default_free.params.map (·.ty), false) ∧
     prog.fns "free" = none ∧
     prog.fnProtos "free" = some (.void, [.ptr .void], false)) ∧
    ((prog.fnStatics "nghttp3_buf_init" ++ prog.globalEnv).lookup "inibuf" = some (4, inibufTy) ∧
     (prog.fnStatics "nghttp3_buf_free" ++ prog.globalEnv).lookup "inibuf" = some (4, inibufTy) ∧
     (prog.fnStatics "nghttp3_buf_free" ++ prog.globalEnv).lookup "nghttp3_mem_free" = none ∧
     (prog.fnStatics "default_free" ++ prog.globalEnv).lookup "free" = none ∧
     (∀ x, isNgEnum x = false → enumConst? prog.tags x = none)) ∧
    (sizeofTy prog.tags (.structTy "nghttp3_buf") = 32 ∧
     alignofTy prog.tags (.structTy "nghttp3_buf") = 8 ∧
     sizeofTy prog.tags u8Ty = 1 ∧
     fieldLayout? prog.tags (.structTy "nghttp3_buf") "begin" = some (0, .ptr u8Ty) ∧
     fieldLayout? prog.tags (.structTy "nghttp3_buf") "end" = some (8, .ptr u8Ty) ∧
     fieldLayout? prog.tags (.structTy "nghttp3_buf") "pos" = some (16, .ptr u8Ty) ∧
     fieldLayout? prog.tags (.structTy "nghttp3_buf") "last" = some (24, .ptr u8Ty) ∧
     fieldLayout? prog.tags (.structTy "nghttp3_mem") "user_data" = some (0, .ptr .void) ∧
     fieldLayout? prog.tags (.structTy "nghttp3_mem") "free" =
       some (16, .typedef "nghttp3_free" (.fnPtr .void [.ptr .void, .ptr .void] false))) ∧
    ((∀ m, GlobalsKept os0.errnoBlk m0 m → BufSentinel (LibGlobals os0.errnoBlk m0) m (.ptr 4 0)) ∧
     (∀ m p, GlobalsKept os0.errnoBlk m0 m → BufSentinel (LibGlobals os0.errnoBlk m0) m p → p = .ptr 4 0)) := by
  rw [init_eq] at hi
  split at hi <;> try contradiction
  rename_i he
  split at hi <;> try contradiction
  rename_i hg0
  split at hi <;> try contradiction
  rename_i hg1
  cases hi
  refine ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
    ⟨rfl, rfl, rfl, rfl, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_⟩⟩
  · exact baseProg_enumConst_none
  · simp only [sizeofTy, sizeofAux, sizeofStructFields, alignofAux,
      baseProg_tags_len,
      show linked.tags.lookup "nghttp3_buf" = some (.structDef bufFields) from rfl,
      alignUp]
    rfl
  · simp only [alignofTy, alignofAux, alignofFields,
      baseProg_tags_len,
      show linked.tags.lookup "nghttp3_buf" = some (.structDef bufFields) from rfl]
    rfl
  · simp only [sizeofTy, sizeofAux, IntKind.bytes, IntKind.bits]
  · simp [fieldLayout?, CTy.unqual, show linked.tags.lookup "nghttp3_buf" = some (.structDef bufFields) from rfl,
      findStructField, bufFields, memberBit, CTy.bitWidth?, alignofTy, alignUp]
  · simp [fieldLayout?, CTy.unqual, show linked.tags.lookup "nghttp3_buf" = some (.structDef bufFields) from rfl,
      findStructField, bufFields, memberBit, CTy.bitWidth?, alignofTy, sizeofTy, alignUp]
  · simp [fieldLayout?, CTy.unqual, show linked.tags.lookup "nghttp3_buf" = some (.structDef bufFields) from rfl,
      findStructField, bufFields, memberBit, CTy.bitWidth?, alignofTy, sizeofTy, alignUp]
  · simp [fieldLayout?, CTy.unqual, show linked.tags.lookup "nghttp3_buf" = some (.structDef bufFields) from rfl,
      findStructField, bufFields, memberBit, CTy.bitWidth?, alignofTy, sizeofTy, alignUp]
  · simp [fieldLayout?, CTy.unqual, show linked.tags.lookup "nghttp3_mem" = some (.structDef memFields) from rfl,
      findStructField, memFields, memberBit, CTy.bitWidth?, alignofTy, alignUp]
  · simp [fieldLayout?, CTy.unqual, show linked.tags.lookup "nghttp3_mem" = some (.structDef memFields) from rfl,
      findStructField, memFields, memberBit, CTy.bitWidth?, alignofTy, sizeofTy, alignUp]
  · intro m kept
    let m0 := initMem eb gb (str 0) he hg0 hg1
    have h4 : m0.blocks 4 = some { size := 1, align := 1, perm := .ro, kind := .global, baseAddr := gb 2, bytes := fun _ => .byte 0, sizeLt := by decide, alignPos := by decide, baseAligned := Nat.mod_one _ } := rfl
    have hm4 : m.blocks 4 = m0.blocks 4 := kept 4 _ h4 (by decide) rfl
    exact ⟨4, _, rfl, ⟨_, h4, by decide, rfl⟩, hm4.trans h4, rfl, rfl⟩
  · intro m p kept ⟨b, blk, hp, ⟨blk0, hb0, hne0, hgk⟩, hmb, hperm, hsz⟩
    have hm_eq := kept b blk0 hb0 hne0 hgk
    rw [hmb] at hm_eq
    injection hm_eq with hblk_eq
    subst hblk_eq
    match b with
    | 0 => exact False.elim (hne0 rfl)
    | 1 => simp [initMem, downcaseMem, inibufMem, markRo, memDefaultMem, versionMem] at hb0; cases hb0; cases hsz
    | 2 => simp [initMem, downcaseMem, inibufMem, markRo, memDefaultMem, versionMem] at hb0; cases hb0; cases hsz
    | 3 => simp [initMem, downcaseMem, inibufMem, markRo, memDefaultMem, versionMem] at hb0; cases hb0; cases hsz
    | 4 => exact hp
    | 5 =>
      have h5 : (initMem eb gb (str 0) he hg0 hg1).blocks 5 =
          some { size := 256, align := 1, perm := .ro, kind := .global, baseAddr := gb 3,
                 bytes := fun i => if i < 256 then .byte (downcaseByte i) else .byte 0,
                 sizeLt := by decide, alignPos := by decide, baseAligned := Nat.mod_one _ } := rfl
      rw [h5] at hb0; injection hb0 with h5eq; subst h5eq; cases hsz
    | 6 =>
      have h6 : (initMem eb gb (str 0) he hg0 hg1).blocks 6 =
          some { size := 256, align := 1, perm := .ro, kind := .global, baseAddr := gb 4,
                 bytes := fun i => if i < 256 then .byte (validAuthByte i) else .byte 0,
                 sizeLt := by decide, alignPos := by decide, baseAligned := Nat.mod_one _ } := rfl
      rw [h6] at hb0; injection hb0 with h6eq; subst h6eq; cases hsz
    | 7 =>
      have h7 : (initMem eb gb (str 0) he hg0 hg1).blocks 7 =
          some { size := 256, align := 1, perm := .ro, kind := .global, baseAddr := gb 5,
                 bytes := fun i => if i < 256 then .byte (validTokenByte i) else .byte 0,
                 sizeLt := by decide, alignPos := by decide, baseAligned := Nat.mod_one _ } := rfl
      rw [h7] at hb0; injection hb0 with h7eq; subst h7eq; cases hsz
    | 8 =>
      have h8 : (initMem eb gb (str 0) he hg0 hg1).blocks 8 =
          some { size := 256, align := 1, perm := .ro, kind := .global, baseAddr := gb 6,
                 bytes := fun i => if i < 256 then .byte (validPathByte i) else .byte 0,
                 sizeLt := by decide, alignPos := by decide, baseAligned := Nat.mod_one _ } := rfl
      rw [h8] at hb0; injection hb0 with h8eq; subst h8eq; cases hsz
    | 9 =>
      have h9 : (initMem eb gb (str 0) he hg0 hg1).blocks 9 =
          some { size := 256, align := 1, perm := .ro, kind := .global, baseAddr := gb 7,
                 bytes := fun i => if i < 256 then .byte (validHdNameByte i) else .byte 0,
                 sizeLt := by decide, alignPos := by decide, baseAligned := Nat.mod_one _ } := rfl
      rw [h9] at hb0; injection hb0 with h9eq; subst h9eq; cases hsz
    | 10 =>
      have h10 : (initMem eb gb (str 0) he hg0 hg1).blocks 10 =
          some { size := 256, align := 1, perm := .ro, kind := .global, baseAddr := gb 8,
                 bytes := fun i => if i < 256 then .byte (validHdValByte i) else .byte 0,
                 sizeLt := by decide, alignPos := by decide, baseAligned := Nat.mod_one _ } := rfl
      rw [h10] at hb0; injection hb0 with h10eq; subst h10eq; cases hsz
    | n + 11 =>
      have hnb : (initMem eb gb (str 0) he hg0 hg1).nextBlock = 11 := rfl
      have hfresh := (initMem eb gb (str 0) he hg0 hg1).fresh (n + 11) (by rw [hnb]; exact Nat.le_add_left 11 n)
      rw [hfresh] at hb0
      cases hb0

theorem mem_fn_layouts {gb sb str eb prog env m0 os0}
    (hi : initProg Nghttp3.contractedFiles gb sb str eb = some (prog, env, m0, os0)) :
    (∃ off ty, fieldLayout? prog.tags (.structTy "nghttp3_mem") "malloc" = some (off, ty) ∧
      ∃ r ps var, ty.unqual = .fnPtr r ps var) ∧
    (∃ off ty, fieldLayout? prog.tags (.structTy "nghttp3_mem") "calloc" = some (off, ty) ∧
      ∃ r ps var, ty.unqual = .fnPtr r ps var) ∧
    (∃ off ty, fieldLayout? prog.tags (.structTy "nghttp3_mem") "realloc" = some (off, ty) ∧
      ∃ r ps var, ty.unqual = .fnPtr r ps var) ∧
    LibGlobals os0.errnoBlk m0 4 := by
  rw [init_eq] at hi
  split at hi <;> try contradiction
  rename_i he
  split at hi <;> try contradiction
  rename_i hg0
  split at hi <;> try contradiction
  rename_i hg1
  cases hi
  refine ⟨⟨8, .typedef "nghttp3_malloc" (.fnPtr (.ptr .void) [sizeTy, .ptr .void] false), ?_, _, _, _, rfl⟩,
    ⟨24, .typedef "nghttp3_calloc" (.fnPtr (.ptr .void) [sizeTy, sizeTy, .ptr .void] false), ?_, _, _, _, rfl⟩,
    ⟨32, .typedef "nghttp3_realloc" (.fnPtr (.ptr .void) [.ptr .void, sizeTy, .ptr .void] false), ?_, _, _, _, rfl⟩, ?_⟩
  · simp [fieldLayout?, CTy.unqual, show linked.tags.lookup "nghttp3_mem" = some (.structDef memFields) from rfl,
      findStructField, memFields, memberBit, CTy.bitWidth?, alignofTy, sizeofTy, alignUp]
  · simp [fieldLayout?, CTy.unqual, show linked.tags.lookup "nghttp3_mem" = some (.structDef memFields) from rfl,
      findStructField, memFields, memberBit, CTy.bitWidth?, alignofTy, sizeofTy, alignUp]
  · simp [fieldLayout?, CTy.unqual, show linked.tags.lookup "nghttp3_mem" = some (.structDef memFields) from rfl,
      findStructField, memFields, memberBit, CTy.bitWidth?, alignofTy, sizeofTy, alignUp]
  · exact ⟨{ size := 1, align := 1, perm := .ro, kind := .global, baseAddr := gb 2, bytes := fun _ => .byte 0, sizeLt := by decide, alignPos := by decide, baseAligned := Nat.mod_one _ }, rfl, by decide, rfl⟩

theorem range_link {gb sb str eb prog env m0 os0}
    (hi : initProg Nghttp3.contractedFiles gb sb str eb = some (prog, env, m0, os0)) :
    (prog.fns "nghttp3_range_init" = some rangeTU_fn_nghttp3_range_init ∧
     prog.fns "nghttp3_range_intersect" = some rangeTU_fn_nghttp3_range_intersect ∧
     prog.fns "nghttp3_range_len" = some rangeTU_fn_nghttp3_range_len ∧
     prog.fns "nghttp3_range_eq" = some rangeTU_fn_nghttp3_range_eq ∧
     prog.fns "nghttp3_range_cut" = some rangeTU_fn_nghttp3_range_cut ∧
     prog.fns "nghttp3_range_not_after" = some rangeTU_fn_nghttp3_range_not_after) ∧
    (sizeofTy prog.tags (.structTy "nghttp3_range") = 16 ∧
     alignofTy prog.tags (.structTy "nghttp3_range") = 8 ∧
     fieldLayout? prog.tags (.structTy "nghttp3_range") "begin" = some (0, u64Ty) ∧
     fieldLayout? prog.tags (.structTy "nghttp3_range") "end" = some (8, u64Ty)) := by
  rw [init_eq] at hi
  split at hi <;> try contradiction
  split at hi <;> try contradiction
  split at hi <;> try contradiction
  cases hi
  refine ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, ?_, ?_, ?_, ?_⟩
  · simp only [sizeofTy, sizeofAux, sizeofStructFields, alignofAux,
      baseProg_tags_len,
      show linked.tags.lookup "nghttp3_range" = some (.structDef rangeFields) from rfl,
      alignUp, IntKind.bytes, IntKind.align, IntKind.bits]
    rfl
  · simp only [alignofTy, alignofAux, alignofFields,
      baseProg_tags_len,
      show linked.tags.lookup "nghttp3_range" = some (.structDef rangeFields) from rfl,
      IntKind.align, IntKind.bytes, IntKind.bits]
    rfl
  · simp [fieldLayout?, CTy.unqual, show linked.tags.lookup "nghttp3_range" = some (.structDef rangeFields) from rfl,
      findStructField, rangeFields, memberBit, CTy.bitWidth?, alignofTy, alignUp, IntKind.align, IntKind.bytes, IntKind.bits]
  · simp [fieldLayout?, CTy.unqual, show linked.tags.lookup "nghttp3_range" = some (.structDef rangeFields) from rfl,
      findStructField, rangeFields, memberBit, CTy.bitWidth?, alignofTy, sizeofTy, alignUp, IntKind.align, IntKind.bytes, IntKind.bits]

theorem opl_link {gb sb str eb prog env m0 os0}
    (hi : initProg Nghttp3.contractedFiles gb sb str eb = some (prog, env, m0, os0)) :
    (prog.fns "nghttp3_opl_init" = some oplTU_fn_nghttp3_opl_init ∧
     prog.fns "nghttp3_opl_push" = some oplTU_fn_nghttp3_opl_push ∧
     prog.fns "nghttp3_opl_pop" = some oplTU_fn_nghttp3_opl_pop ∧
     prog.fns "nghttp3_opl_clear" = some oplTU_fn_nghttp3_opl_clear) ∧
    (sizeofTy prog.tags (.structTy "nghttp3_opl") = 8 ∧
     alignofTy prog.tags (.structTy "nghttp3_opl") = 8 ∧
     fieldLayout? prog.tags (.structTy "nghttp3_opl") "head" = some (0, .ptr oplEntryTy) ∧
     sizeofTy prog.tags (.structTy "nghttp3_opl_entry") = 8 ∧
     alignofTy prog.tags (.structTy "nghttp3_opl_entry") = 8 ∧
     fieldLayout? prog.tags (.structTy "nghttp3_opl_entry") "next" = some (0, .ptr oplEntryTy)) := by
  rw [init_eq] at hi
  split at hi <;> try contradiction
  split at hi <;> try contradiction
  split at hi <;> try contradiction
  cases hi
  refine ⟨⟨rfl, rfl, rfl, rfl⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [sizeofTy, sizeofAux, sizeofStructFields, alignofAux,
      baseProg_tags_len,
      show linked.tags.lookup "nghttp3_opl" = some (.structDef oplFields) from rfl,
      alignUp]
    rfl
  · simp only [alignofTy, alignofAux, alignofFields,
      baseProg_tags_len,
      show linked.tags.lookup "nghttp3_opl" = some (.structDef oplFields) from rfl]
    rfl
  · simp [fieldLayout?, CTy.unqual, show linked.tags.lookup "nghttp3_opl" = some (.structDef oplFields) from rfl,
      findStructField, oplFields, memberBit, CTy.bitWidth?, alignofTy, alignUp]
  · simp only [sizeofTy, sizeofAux, sizeofStructFields, alignofAux,
      baseProg_tags_len,
      show linked.tags.lookup "nghttp3_opl_entry" = some (.structDef oplEntryFields) from rfl,
      alignUp]
    rfl
  · simp only [alignofTy, alignofAux, alignofFields,
      baseProg_tags_len,
      show linked.tags.lookup "nghttp3_opl_entry" = some (.structDef oplEntryFields) from rfl]
    rfl
  · simp [fieldLayout?, CTy.unqual, show linked.tags.lookup "nghttp3_opl_entry" = some (.structDef oplEntryFields) from rfl,
      findStructField, oplEntryFields, memberBit, CTy.bitWidth?, alignofTy, alignUp]

theorem str_init_facts {gb sb str eb prog env m0 os0}
    (hi : initProg Nghttp3.contractedFiles gb sb str eb = some (prog, env, m0, os0)) :
    (prog.fns "nghttp3_cpymem" = some strTU_fn_nghttp3_cpymem ∧
     prog.fns "nghttp3_downcase" = some strTU_fn_nghttp3_downcase ∧
     prog.fns "memcpy" = none ∧
     prog.fnProtos "memcpy" = some (.ptr .void, [.ptr .void, .ptr (.const_ .void), sizeTy], false) ∧
     (prog.fnStatics "nghttp3_cpymem" ++ prog.globalEnv).lookup "memcpy" = none ∧
     (prog.fnStatics "nghttp3_downcase" ++ prog.globalEnv).lookup "nghttp3_downcase_tbl" = some (5, downcaseTblTy) ∧
     (∀ x, isNgEnum x = false → enumConst? prog.tags x = none) ∧
     sizeofTy prog.tags u8Ty = 1 ∧
     sizeofTy prog.tags (.const_ u8Ty) = 1) ∧
    ∀ m, GlobalsKept os0.errnoBlk m0 m →
      ∃ blk, m.blocks 5 = some blk ∧ blk.size = 256 ∧
        ∀ c : BitVec 8,
          readVal prog.tags m 5 (Int64.ofInt (c.toNat : Int)) (.const_ u8Ty) =
            some (.int .u8 (BitVec.ofNat 8 (downcaseByte c.toNat).toNat)) := by
  rw [init_eq] at hi
  split at hi <;> try contradiction
  rename_i he
  split at hi <;> try contradiction
  rename_i hg0
  split at hi <;> try contradiction
  rename_i hg1
  cases hi
  refine ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, baseProg_enumConst_none, ?_, ?_⟩, ?_⟩
  · simp only [sizeofTy, sizeofAux, IntKind.bytes, IntKind.bits]
  · simp only [sizeofTy, sizeofAux, IntKind.bytes, IntKind.bits]
  · intro m kept
    let m0 := initMem eb gb (str 0) he hg0 hg1
    let blk5 : Block :=
      { size := 256, align := 1, perm := .ro, kind := .global, baseAddr := gb 3,
        bytes := fun i => if i < 256 then .byte (downcaseByte i) else .byte 0,
        sizeLt := by decide, alignPos := by decide, baseAligned := Nat.mod_one _ }
    have h5 : m0.blocks 5 = some blk5 := rfl
    have hm5 : m.blocks 5 = some blk5 := (kept 5 blk5 h5 (by decide) rfl).trans h5
    refine ⟨blk5, hm5, rfl, fun c => ?_⟩
    have hclt : c.toNat < 256 := c.isLt
    have hoff : (Int64.ofInt (c.toNat : Int)).toInt = (c.toNat : Int) :=
      C99.Proof.int64_ofInt_toInt (by omega) (by omega)
    unfold readVal
    simp only [CTy.unqual, CTy.intKind?, bind, Option.bind, hm5,
      show IntKind.u8.align = 1 from rfl, show IntKind.u8.bytes = 1 from rfl,
      Mem.isAligned, hoff, Mem.readBytes, Mem.inBounds, Int.toNat_natCast,
      List.range, List.range.loop, List.map, Nat.add_zero]
    have hlo : (0 : Int) ≤ (c.toNat : Int) := Int.natCast_nonneg _
    have hhi : c.toNat + 1 ≤ blk5.size := by change c.toNat + 1 ≤ 256; omega
    have hmod1 : (blk5.baseAddr.toNat + c.toNat) % 1 = 0 := Nat.mod_one _
    have hpos1 : (1 : Nat) > 0 := by decide
    have hbyte : blk5.bytes c.toNat = MemByte.byte (downcaseByte c.toNat) := by
      show (if c.toNat < 256 then MemByte.byte (downcaseByte c.toNat) else MemByte.byte 0) = _
      simp [hclt]
    simp only [hlo, hhi, hmod1, hpos1, decide_true, beq_self_eq_true, Bool.and_self,
      guard, ↓reduceIte, pure, Pure.pure, hbyte]
    simp [Mem.decodeInt, Mem.decodeInt.go, IntKind.bytes, IntKind.bits]

theorem conv_link {gb sb str eb prog env m0 os0}
    (hi : initProg Nghttp3.contractedFiles gb sb str eb = some (prog, env, m0, os0)) :
    (prog.fns "nghttp3_get_uvarint" = some convTU_fn_nghttp3_get_uvarint ∧
     prog.fnProtos "nghttp3_get_uvarint" = some (.ptr (.const_ u8Ty), [.ptr u64Ty, .ptr (.const_ u8Ty)], false) ∧
     prog.fns "nghttp3_get_uvarintlen" = some convTU_fn_nghttp3_get_uvarintlen ∧
     prog.fnProtos "nghttp3_get_uvarintlen" = some (sizeTy, [.ptr (.const_ u8Ty)], false) ∧
     prog.fns "nghttp3_get_varint" = some convTU_fn_nghttp3_get_varint ∧
     prog.fnProtos "nghttp3_get_varint" = some (.ptr (.const_ u8Ty), [.ptr (.typedef "int64_t" (.int .i64)), .ptr (.const_ u8Ty)], false) ∧
     prog.fns "nghttp3_put_uvarint" = some convTU_fn_nghttp3_put_uvarint ∧
     prog.fnProtos "nghttp3_put_uvarint" = some (.ptr u8Ty, [.ptr u8Ty, u64Ty], false) ∧
     prog.fns "nghttp3_put_uvarintlen" = some convTU_fn_nghttp3_put_uvarintlen ∧
     prog.fnProtos "nghttp3_put_uvarintlen" = some (sizeTy, [u64Ty], false)) ∧
    (prog.fns "nghttp3_put_uint64be" = some convTU_fn_nghttp3_put_uint64be ∧
     prog.fnProtos "nghttp3_put_uint64be" = some (.ptr u8Ty, [.ptr u8Ty, u64Ty], false) ∧
     prog.fns "nghttp3_put_uint32be" = some convTU_fn_nghttp3_put_uint32be ∧
     prog.fnProtos "nghttp3_put_uint32be" = some (.ptr u8Ty, [.ptr u8Ty, .typedef "uint32_t" (.int .u32)], false) ∧
     prog.fns "nghttp3_put_uint16be" = some convTU_fn_nghttp3_put_uint16be ∧
     prog.fnProtos "nghttp3_put_uint16be" = some (.ptr u8Ty, [.ptr u8Ty, .typedef "uint16_t" (.int .u16)], false) ∧
     prog.fns "nghttp3_ord_stream_id" = some convTU_fn_nghttp3_ord_stream_id ∧
     prog.fns "nghttp3_cpymem" = some strTU_fn_nghttp3_cpymem ∧
     prog.fnProtos "nghttp3_cpymem" = some (.ptr u8Ty, [.ptr u8Ty, .ptr (.const_ u8Ty), sizeTy], false) ∧
     prog.fns "memcpy" = none ∧
     prog.fnProtos "memcpy" = some (.ptr .void, [.ptr .void, .ptr (.const_ .void), sizeTy], false)) ∧
    ((∀ f, prog.fnStatics f = contractFnScope f) ∧
     prog.globalEnv = initEnv ∧
     (∀ x, isNgEnum x = false → enumConst? prog.tags x = none) ∧
     sizeofTy prog.tags u8Ty = 1 ∧
     sizeofTy prog.tags (.const_ u8Ty) = 1) := by
  rw [init_eq] at hi
  split at hi <;> try contradiction
  split at hi <;> try contradiction
  split at hi <;> try contradiction
  cases hi
  refine ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
    ⟨fun _ => rfl, rfl, baseProg_enumConst_none, ?_, ?_⟩⟩
  · simp only [sizeofTy, sizeofAux, IntKind.bytes, IntKind.bits]
  · simp only [sizeofTy, sizeofAux, IntKind.bytes, IntKind.bits]

theorem settings_link {gb sb str eb prog env m0 os0}
    (hi : initProg Nghttp3.contractedFiles gb sb str eb = some (prog, env, m0, os0)) :
    (prog.fns "nghttp3_settings_default_versioned" = some settingsTU_fn_nghttp3_settings_default_versioned ∧
     prog.fnProtos "nghttp3_settings_default_versioned" = some (.void, [.int .i32, .ptr settingsTy], false) ∧
     prog.fns "nghttp3_settingslen_version" = some settingsTU_fn_nghttp3_settingslen_version ∧
     prog.fnProtos "nghttp3_settingslen_version" = some (sizeTy, [.int .i32], false) ∧
     prog.fns "settings_copy" = some settingsTU_fn_settings_copy ∧
     prog.fnProtos "settings_copy" = some (.void, [.ptr settingsTy, .ptr (.const_ settingsTy), .int .i32], false) ∧
     prog.fns "nghttp3_settings_convert_to_latest" = some settingsTU_fn_nghttp3_settings_convert_to_latest ∧
     prog.fnProtos "nghttp3_settings_convert_to_latest" = some (.ptr (.const_ settingsTy), [.ptr settingsTy, .int .i32, .ptr (.const_ settingsTy)], false) ∧
     prog.fns "nghttp3_settings_convert_to_old" = some settingsTU_fn_nghttp3_settings_convert_to_old ∧
     prog.fnProtos "nghttp3_settings_convert_to_old" = some (.void, [.int .i32, .ptr settingsTy, .ptr (.const_ settingsTy)], false)) ∧
    (prog.fns "memset" = none ∧
     prog.fnProtos "memset" = some (.ptr .void, [.ptr .void, .int .i32, sizeTy], false) ∧
     prog.fns "memcpy" = none ∧
     prog.fnProtos "memcpy" = some (.ptr .void, [.ptr .void, .ptr (.const_ .void), sizeTy], false) ∧
     prog.fns "nghttp3_unreachable_fail" = none ∧
     prog.fns "__assert_fail" = none ∧
     (∀ f, prog.fnStatics f = contractFnScope f) ∧
     prog.globalEnv = initEnv ∧
     (∀ x, isNgEnum x = false → enumConst? prog.tags x = none)) ∧
    (sizeofTy prog.tags (.structTy "nghttp3_settings") = 72 ∧
     alignofTy prog.tags (.structTy "nghttp3_settings") = 8 ∧
     fieldLayout? prog.tags (.structTy "nghttp3_settings") "max_field_section_size" = some (0, u64sTy) ∧
     fieldLayout? prog.tags (.structTy "nghttp3_settings") "qpack_max_dtable_capacity" = some (8, sizeTy) ∧
     fieldLayout? prog.tags (.structTy "nghttp3_settings") "qpack_encoder_max_dtable_capacity" = some (16, sizeTy) ∧
     fieldLayout? prog.tags (.structTy "nghttp3_settings") "qpack_blocked_streams" = some (24, sizeTy) ∧
     fieldLayout? prog.tags (.structTy "nghttp3_settings") "enable_connect_protocol" = some (32, u8sTy) ∧
     fieldLayout? prog.tags (.structTy "nghttp3_settings") "h3_datagram" = some (33, u8sTy) ∧
     fieldLayout? prog.tags (.structTy "nghttp3_settings") "origin_list" = some (40, .ptr (.const_ (.typedef "nghttp3_vec" (.structTy "nghttp3_vec")))) ∧
     fieldLayout? prog.tags (.structTy "nghttp3_settings") "glitch_ratelim_burst" = some (48, u64sTy) ∧
     fieldLayout? prog.tags (.structTy "nghttp3_settings") "glitch_ratelim_rate" = some (56, u64sTy) ∧
     fieldLayout? prog.tags (.structTy "nghttp3_settings") "qpack_indexing_strat" = some (64, qpackStratTy)) := by
  rw [init_eq] at hi
  split at hi <;> try contradiction
  split at hi <;> try contradiction
  split at hi <;> try contradiction
  cases hi
  have hlk : linked.tags.lookup "nghttp3_settings" = some (.structDef settingsFields) := rfl
  have hlen : linked.tags.length = 69 := baseProg_tags_len
  refine ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl, rfl, baseProg_enumConst_none⟩,
    ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · simp only [sizeofTy, sizeofAux, sizeofStructFields, alignofAux, hlen, hlk,
      alignUp, IntKind.bytes, IntKind.align, IntKind.bits]; rfl
  · simp only [alignofTy, alignofAux, alignofFields, hlen, hlk,
      IntKind.align, IntKind.bytes, IntKind.bits]; rfl
  · simp [fieldLayout?, CTy.unqual, hlk, findStructField, settingsFields, memberBit, CTy.bitWidth?, alignofTy, alignUp, IntKind.align, IntKind.bytes, IntKind.bits]
  · simp [fieldLayout?, CTy.unqual, hlk, findStructField, settingsFields, memberBit, CTy.bitWidth?, alignofTy, sizeofTy, alignUp, IntKind.align, IntKind.bytes, IntKind.bits]
  · simp [fieldLayout?, CTy.unqual, hlk, findStructField, settingsFields, memberBit, CTy.bitWidth?, alignofTy, sizeofTy, alignUp, IntKind.align, IntKind.bytes, IntKind.bits]
  · simp [fieldLayout?, CTy.unqual, hlk, findStructField, settingsFields, memberBit, CTy.bitWidth?, alignofTy, sizeofTy, alignUp, IntKind.align, IntKind.bytes, IntKind.bits]
  · simp [fieldLayout?, CTy.unqual, hlk, findStructField, settingsFields, memberBit, CTy.bitWidth?, alignofTy, sizeofTy, alignUp, IntKind.align, IntKind.bytes, IntKind.bits]
  · simp [fieldLayout?, CTy.unqual, hlk, findStructField, settingsFields, memberBit, CTy.bitWidth?, alignofTy, sizeofTy, alignUp, IntKind.align, IntKind.bytes, IntKind.bits]
  · simp [fieldLayout?, CTy.unqual, hlk, findStructField, settingsFields, memberBit, CTy.bitWidth?, alignofTy, sizeofTy, alignUp, IntKind.align, IntKind.bytes, IntKind.bits]
  · simp [fieldLayout?, CTy.unqual, hlk, findStructField, settingsFields, memberBit, CTy.bitWidth?, alignofTy, sizeofTy, alignUp, IntKind.align, IntKind.bytes, IntKind.bits]
  · simp [fieldLayout?, CTy.unqual, hlk, findStructField, settingsFields, memberBit, CTy.bitWidth?, alignofTy, sizeofTy, alignUp, IntKind.align, IntKind.bytes, IntKind.bits]
  · simp [fieldLayout?, CTy.unqual, hlk, findStructField, settingsFields, memberBit, CTy.bitWidth?, alignofTy, sizeofTy, alignUp, IntKind.align, IntKind.bytes, IntKind.bits]

theorem ringbuf_link {gb sb str eb prog env m0 os0}
    (hi : initProg Nghttp3.contractedFiles gb sb str eb = some (prog, env, m0, os0)) :
    (prog.fns "ispow2" = some ringbufTU_fn_ispow2 ∧
     prog.fnProtos "ispow2" = some (.int .i32, [sizeTy], false) ∧
     prog.fns "nghttp3_ringbuf_len" = some ringbufTU_fn_nghttp3_ringbuf_len ∧
     prog.fns "nghttp3_min_unsigned_long_int" = some ringbufTU_fn_nghttp3_min_unsigned_long_int ∧
     prog.fnProtos "nghttp3_min_unsigned_long_int" = some (.int .u64, [.int .u64, .int .u64], false) ∧
     prog.fns "nghttp3_ringbuf_init" = some ringbufTU_fn_nghttp3_ringbuf_init ∧
     prog.fns "nghttp3_ringbuf_free" = some ringbufTU_fn_nghttp3_ringbuf_free ∧
     prog.fns "nghttp3_ringbuf_push_front" = some ringbufTU_fn_nghttp3_ringbuf_push_front ∧
     prog.fns "nghttp3_ringbuf_push_back" = some ringbufTU_fn_nghttp3_ringbuf_push_back ∧
     prog.fns "nghttp3_ringbuf_pop_front" = some ringbufTU_fn_nghttp3_ringbuf_pop_front ∧
     prog.fns "nghttp3_ringbuf_pop_back" = some ringbufTU_fn_nghttp3_ringbuf_pop_back ∧
     prog.fns "nghttp3_ringbuf_resize" = some ringbufTU_fn_nghttp3_ringbuf_resize ∧
     prog.fns "nghttp3_ringbuf_get" = some ringbufTU_fn_nghttp3_ringbuf_get ∧
     prog.fns "nghttp3_ringbuf_full" = some ringbufTU_fn_nghttp3_ringbuf_full ∧
     prog.fns "nghttp3_ringbuf_reserve" = some ringbufTU_fn_nghttp3_ringbuf_reserve) ∧
    (prog.fns "nghttp3_mem_malloc" = some memTU_fn_nghttp3_mem_malloc ∧
     prog.fnProtos "nghttp3_mem_malloc" = some (.ptr .void, [.ptr (.const_ memTy), sizeTy], false) ∧
     prog.fns "nghttp3_mem_free" = some memTU_fn_nghttp3_mem_free ∧
     prog.fnProtos "nghttp3_mem_free" = some (.void, [.ptr (.const_ memTy), .ptr .void], false) ∧
     prog.fns "default_malloc" = some memTU_fn_default_malloc ∧
     prog.fns "default_free" = some memTU_fn_default_free ∧
     prog.fns "malloc" = none ∧
     prog.fns "free" = none ∧
     prog.fns "memcpy" = none ∧
     prog.fnProtos "memcpy" = some (.ptr .void, [.ptr .void, .ptr (.const_ .void), sizeTy], false)) ∧
    (sizeofTy prog.tags (.structTy "nghttp3_ringbuf") = 48 ∧
     alignofTy prog.tags (.structTy "nghttp3_ringbuf") = 8 ∧
     fieldLayout? prog.tags (.structTy "nghttp3_ringbuf") "buf" = some (0, .ptr u8sTy) ∧
     fieldLayout? prog.tags (.structTy "nghttp3_ringbuf") "mem" = some (8, .ptr (.const_ memTy)) ∧
     fieldLayout? prog.tags (.structTy "nghttp3_ringbuf") "nmemb" = some (16, sizeTy) ∧
     fieldLayout? prog.tags (.structTy "nghttp3_ringbuf") "size" = some (24, sizeTy) ∧
     fieldLayout? prog.tags (.structTy "nghttp3_ringbuf") "first" = some (32, sizeTy) ∧
     fieldLayout? prog.tags (.structTy "nghttp3_ringbuf") "len" = some (40, sizeTy)) := by
  rw [init_eq] at hi
  split at hi <;> try contradiction
  split at hi <;> try contradiction
  split at hi <;> try contradiction
  cases hi
  have hlk : linked.tags.lookup "nghttp3_ringbuf" = some (.structDef ringbufFields) := rfl
  have hlen : linked.tags.length = 69 := baseProg_tags_len
  refine ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
    ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · simp only [sizeofTy, sizeofAux, sizeofStructFields, alignofAux, hlen, hlk,
      alignUp, IntKind.bytes, IntKind.align, IntKind.bits]; rfl
  · simp only [alignofTy, alignofAux, alignofFields, hlen, hlk,
      IntKind.align, IntKind.bytes, IntKind.bits]; rfl
  · simp [fieldLayout?, CTy.unqual, hlk, findStructField, ringbufFields, memberBit, CTy.bitWidth?, alignofTy, alignUp]
  · simp [fieldLayout?, CTy.unqual, hlk, findStructField, ringbufFields, memberBit, CTy.bitWidth?, alignofTy, sizeofTy, alignUp]
  · simp [fieldLayout?, CTy.unqual, hlk, findStructField, ringbufFields, memberBit, CTy.bitWidth?, alignofTy, sizeofTy, alignUp, IntKind.align, IntKind.bytes, IntKind.bits]
  · simp [fieldLayout?, CTy.unqual, hlk, findStructField, ringbufFields, memberBit, CTy.bitWidth?, alignofTy, sizeofTy, alignUp, IntKind.align, IntKind.bytes, IntKind.bits]
  · simp [fieldLayout?, CTy.unqual, hlk, findStructField, ringbufFields, memberBit, CTy.bitWidth?, alignofTy, sizeofTy, alignUp, IntKind.align, IntKind.bytes, IntKind.bits]
  · simp [fieldLayout?, CTy.unqual, hlk, findStructField, ringbufFields, memberBit, CTy.bitWidth?, alignofTy, sizeofTy, alignUp, IntKind.align, IntKind.bytes, IntKind.bits]

theorem rcbuf_link {gb sb str eb prog env m0 os0}
    (hi : initProg Nghttp3.contractedFiles gb sb str eb = some (prog, env, m0, os0)) :
    (prog.fns "nghttp3_rcbuf_new" = some rcbufTU_fn_nghttp3_rcbuf_new ∧
     prog.fnProtos "nghttp3_rcbuf_new" = some (.int .i32, [.ptr (.ptr rcbufTy), sizeTy, .ptr (.const_ memTy)], false) ∧
     prog.fns "nghttp3_rcbuf_new2" = some rcbufTU_fn_nghttp3_rcbuf_new2 ∧
     prog.fns "nghttp3_rcbuf_del" = some rcbufTU_fn_nghttp3_rcbuf_del ∧
     prog.fnProtos "nghttp3_rcbuf_del" = some (.void, [.ptr rcbufTy], false) ∧
     prog.fns "nghttp3_rcbuf_incref" = some rcbufTU_fn_nghttp3_rcbuf_incref ∧
     prog.fnProtos "nghttp3_rcbuf_incref" = some (.void, [.ptr rcbufTy], false) ∧
     prog.fns "nghttp3_rcbuf_decref" = some rcbufTU_fn_nghttp3_rcbuf_decref ∧
     prog.fnProtos "nghttp3_rcbuf_decref" = some (.void, [.ptr rcbufTy], false) ∧
     prog.fns "nghttp3_rcbuf_is_static" = some rcbufTU_fn_nghttp3_rcbuf_is_static ∧
     prog.fnProtos "nghttp3_rcbuf_is_static" = some (.int .i32, [.ptr (.const_ rcbufTy)], false) ∧
     prog.fns "nghttp3_downcase_byte" = some rcbufTU_fn_nghttp3_downcase_byte) ∧
    (prog.fns "nghttp3_mem_malloc" = some memTU_fn_nghttp3_mem_malloc ∧
     prog.fnProtos "nghttp3_mem_malloc" = some (.ptr .void, [.ptr (.const_ memTy), sizeTy], false) ∧
     prog.fns "nghttp3_mem_free" = some memTU_fn_nghttp3_mem_free ∧
     prog.fnProtos "nghttp3_mem_free" = some (.void, [.ptr (.const_ memTy), .ptr .void], false) ∧
     prog.fns "default_free" = some memTU_fn_default_free ∧
     prog.fns "free" = none ∧
     prog.fnProtos "free" = some (.void, [.ptr .void], false) ∧
     prog.fns "nghttp3_cpymem" = some strTU_fn_nghttp3_cpymem ∧
     prog.fns "__assert_fail" = none ∧
     (∀ f, prog.fnStatics f = contractFnScope f) ∧
     prog.globalEnv = initEnv ∧
     (∀ x, isNgEnum x = false → enumConst? prog.tags x = none)) ∧
    (sizeofTy prog.tags (.structTy "nghttp3_rcbuf") = 32 ∧
     alignofTy prog.tags (.structTy "nghttp3_rcbuf") = 8 ∧
     fieldLayout? prog.tags (.structTy "nghttp3_rcbuf") "mem" = some (0, .ptr (.const_ memTy)) ∧
     fieldLayout? prog.tags (.structTy "nghttp3_rcbuf") "base" = some (8, .ptr u8sTy) ∧
     fieldLayout? prog.tags (.structTy "nghttp3_rcbuf") "len" = some (16, sizeTy) ∧
     fieldLayout? prog.tags (.structTy "nghttp3_rcbuf") "ref" = some (24, i32sTy) ∧
     fieldLayout? prog.tags (.structTy "nghttp3_mem") "user_data" = some (0, .ptr .void) ∧
     fieldLayout? prog.tags (.structTy "nghttp3_mem") "malloc" =
       some (8, .typedef "nghttp3_malloc" (.fnPtr (.ptr .void) [sizeTy, .ptr .void] false)) ∧
     fieldLayout? prog.tags (.structTy "nghttp3_mem") "free" =
       some (16, .typedef "nghttp3_free" (.fnPtr .void [.ptr .void, .ptr .void] false))) := by
  rw [init_eq] at hi
  split at hi <;> try contradiction
  split at hi <;> try contradiction
  split at hi <;> try contradiction
  cases hi
  have hlk : linked.tags.lookup "nghttp3_rcbuf" = some (.structDef rcbufFields) := rfl
  have hlkM : linked.tags.lookup "nghttp3_mem" = some (.structDef memFields) := rfl
  have hlen : linked.tags.length = 69 := baseProg_tags_len
  refine ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl, rfl, baseProg_enumConst_none⟩,
    ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · simp only [sizeofTy, sizeofAux, sizeofStructFields, alignofAux, hlen, hlk,
      alignUp, IntKind.bytes, IntKind.align, IntKind.bits]; rfl
  · simp only [alignofTy, alignofAux, alignofFields, hlen, hlk,
      IntKind.align, IntKind.bytes, IntKind.bits]; rfl
  · simp [fieldLayout?, CTy.unqual, hlk, findStructField, rcbufFields, memberBit, CTy.bitWidth?, alignofTy, alignUp]
  · simp [fieldLayout?, CTy.unqual, hlk, findStructField, rcbufFields, memberBit, CTy.bitWidth?, alignofTy, sizeofTy, alignUp]
  · simp [fieldLayout?, CTy.unqual, hlk, findStructField, rcbufFields, memberBit, CTy.bitWidth?, alignofTy, sizeofTy, alignUp, IntKind.align, IntKind.bytes, IntKind.bits]
  · simp [fieldLayout?, CTy.unqual, hlk, findStructField, rcbufFields, memberBit, CTy.bitWidth?, alignofTy, sizeofTy, alignUp, IntKind.align, IntKind.bytes, IntKind.bits]
  · simp [fieldLayout?, CTy.unqual, hlkM, findStructField, memFields, memberBit, CTy.bitWidth?, alignofTy, alignUp]
  · simp [fieldLayout?, CTy.unqual, hlkM, findStructField, memFields, memberBit, CTy.bitWidth?, alignofTy, sizeofTy, alignUp]
  · simp [fieldLayout?, CTy.unqual, hlkM, findStructField, memFields, memberBit, CTy.bitWidth?, alignofTy, sizeofTy, alignUp]

theorem callbacks_link {gb sb str eb prog env m0 os0}
    (hi : initProg Nghttp3.contractedFiles gb sb str eb = some (prog, env, m0, os0)) :
    (prog.fns "nghttp3_callbackslen_version" = some callbacksTU_fn_nghttp3_callbackslen_version ∧
     prog.fnProtos "nghttp3_callbackslen_version" = some (sizeTy, [.int .i32], false) ∧
     prog.fns "callbacks_copy" = some callbacksTU_fn_callbacks_copy ∧
     prog.fnProtos "callbacks_copy" = some (.void, [.ptr callbacksTy, .ptr (.const_ callbacksTy), .int .i32], false) ∧
     prog.fns "nghttp3_callbacks_convert_to_latest" = some callbacksTU_fn_nghttp3_callbacks_convert_to_latest ∧
     prog.fns "nghttp3_callbacks_convert_to_old" = some callbacksTU_fn_nghttp3_callbacks_convert_to_old) ∧
    (prog.fns "memset" = none ∧
     prog.fnProtos "memset" = some (.ptr .void, [.ptr .void, .int .i32, sizeTy], false) ∧
     prog.fns "memcpy" = none ∧
     prog.fnProtos "memcpy" = some (.ptr .void, [.ptr .void, .ptr (.const_ .void), sizeTy], false) ∧
     prog.fns "nghttp3_unreachable_fail" = none ∧
     prog.fns "__assert_fail" = none ∧
     (∀ f, prog.fnStatics f = contractFnScope f) ∧
     prog.globalEnv = initEnv ∧
     (∀ x, isNgEnum x = false → enumConst? prog.tags x = none)) ∧
    (sizeofTy prog.tags (.structTy "nghttp3_callbacks") = 160 ∧
     alignofTy prog.tags (.structTy "nghttp3_callbacks") = 8 ∧
     fieldLayout? prog.tags (.structTy "nghttp3_callbacks") "recv_settings" =
       some (112, .typedef "nghttp3_recv_settings" (.fnPtr (.int .i32) [.ptr connTy, .ptr (.const_ settingsTy), .ptr .void] false)) ∧
     fieldLayout? prog.tags (.structTy "nghttp3_callbacks") "rand" =
       some (136, .typedef "nghttp3_rand" (.fnPtr .void [.ptr u8sTy, sizeTy] false)) ∧
     fieldLayout? prog.tags (.structTy "nghttp3_callbacks") "recv_settings2" =
       some (144, .typedef "nghttp3_recv_settings2" (.fnPtr (.int .i32) [.ptr connTy, .ptr (.const_ protoSettingsTy), .ptr .void] false))) := by
  rw [init_eq] at hi
  split at hi <;> try contradiction
  split at hi <;> try contradiction
  split at hi <;> try contradiction
  cases hi
  have hlk : linked.tags.lookup "nghttp3_callbacks" = some (.structDef callbacksFields) := rfl
  have hlen : linked.tags.length = 69 := baseProg_tags_len
  refine ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩,
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl, rfl, baseProg_enumConst_none⟩,
    ⟨?_, ?_, ?_, ?_, ?_⟩⟩
  · simp only [sizeofTy, sizeofAux, sizeofStructFields, alignofAux, hlen, hlk, alignUp]; rfl
  · simp only [alignofTy, alignofAux, alignofFields, hlen, hlk]; rfl
  · simp [fieldLayout?, CTy.unqual, hlk, findStructField, callbacksFields, memberBit, CTy.bitWidth?, alignofTy, sizeofTy, alignUp]
  · simp [fieldLayout?, CTy.unqual, hlk, findStructField, callbacksFields, memberBit, CTy.bitWidth?, alignofTy, sizeofTy, alignUp]
  · simp [fieldLayout?, CTy.unqual, hlk, findStructField, callbacksFields, memberBit, CTy.bitWidth?, alignofTy, sizeofTy, alignUp]

theorem ratelim_link {gb sb str eb prog env m0 os0}
    (hi : initProg Nghttp3.contractedFiles gb sb str eb = some (prog, env, m0, os0)) :
    (prog.fns "nghttp3_ratelim_init" = some ratelimTU_fn_nghttp3_ratelim_init ∧
     prog.fns "ratelim_update" = some ratelimTU_fn_ratelim_update ∧
     prog.fnProtos "ratelim_update" = some (.void, [.ptr ratelimTy, tstampTy], false) ∧
     prog.fns "nghttp3_ratelim_drain" = some ratelimTU_fn_nghttp3_ratelim_drain ∧
     prog.fns ratelimMinName = some ratelimMinFn ∧
     prog.fnProtos ratelimMinName = some (.int .u64, [.int .u64, .int .u64], false) ∧
     prog.fns "__assert_fail" = none ∧
     (∀ f, prog.fnStatics f = contractFnScope f) ∧
     prog.globalEnv = initEnv ∧
     (∀ x, isNgEnum x = false → enumConst? prog.tags x = none)) ∧
    (sizeofTy prog.tags (.structTy "nghttp3_ratelim") = 40 ∧
     alignofTy prog.tags (.structTy "nghttp3_ratelim") = 8 ∧
     fieldLayout? prog.tags (.structTy "nghttp3_ratelim") "burst" = some (0, u64sTy) ∧
     fieldLayout? prog.tags (.structTy "nghttp3_ratelim") "rate" = some (8, u64sTy) ∧
     fieldLayout? prog.tags (.structTy "nghttp3_ratelim") "tokens" = some (16, u64sTy) ∧
     fieldLayout? prog.tags (.structTy "nghttp3_ratelim") "carry" = some (24, u64sTy) ∧
     fieldLayout? prog.tags (.structTy "nghttp3_ratelim") "ts" = some (32, tstampTy)) := by
  rw [init_eq] at hi
  split at hi <;> try contradiction
  split at hi <;> try contradiction
  split at hi <;> try contradiction
  cases hi
  have hlk : linked.tags.lookup "nghttp3_ratelim" = some (.structDef ratelimFields) := rfl
  have hlen : linked.tags.length = 69 := baseProg_tags_len
  refine ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl, rfl, baseProg_enumConst_none⟩,
    ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · simp only [sizeofTy, sizeofAux, sizeofStructFields, alignofAux, hlen, hlk,
      alignUp, IntKind.bytes, IntKind.align, IntKind.bits]; rfl
  · simp only [alignofTy, alignofAux, alignofFields, hlen, hlk,
      IntKind.align, IntKind.bytes, IntKind.bits]; rfl
  · simp [fieldLayout?, CTy.unqual, hlk, findStructField, ratelimFields, memberBit, CTy.bitWidth?, alignofTy, alignUp, IntKind.align, IntKind.bytes, IntKind.bits]
  · simp [fieldLayout?, CTy.unqual, hlk, findStructField, ratelimFields, memberBit, CTy.bitWidth?, alignofTy, sizeofTy, alignUp, IntKind.align, IntKind.bytes, IntKind.bits]
  · simp [fieldLayout?, CTy.unqual, hlk, findStructField, ratelimFields, memberBit, CTy.bitWidth?, alignofTy, sizeofTy, alignUp, IntKind.align, IntKind.bytes, IntKind.bits]
  · simp [fieldLayout?, CTy.unqual, hlk, findStructField, ratelimFields, memberBit, CTy.bitWidth?, alignofTy, sizeofTy, alignUp, IntKind.align, IntKind.bytes, IntKind.bits]
  · simp [fieldLayout?, CTy.unqual, hlk, findStructField, ratelimFields, memberBit, CTy.bitWidth?, alignofTy, sizeofTy, alignUp, IntKind.align, IntKind.bytes, IntKind.bits]

theorem ratelim_init_min_binding {gb sb str eb prog env m0 os0}
    (hi : initProg Nghttp3.contractedFiles gb sb str eb = some (prog, env, m0, os0)) :
    (prog.fnStatics "nghttp3_ratelim_init" ++ prog.globalEnv).lookup
      "nghttp3_min_unsigned_long_int" = some (19, .typedef ratelimMinName .void) := by
  obtain ⟨⟨_, _, _, _, _, _, _, hstat, henv, _⟩, _⟩ := ratelim_link hi
  rw [hstat, henv]
  rfl

private def tblBlock (g : UInt64) (f : Nat → UInt8) : Block :=
  { size := 256, align := 1, perm := .ro, kind := .global, baseAddr := g,
    bytes := fun i => if i < 256 then .byte (f i) else .byte 0,
    sizeLt := by decide, alignPos := by decide, baseAligned := Nat.mod_one _ }

private theorem readVal_i8_tbl (tags : TypeEnv) (m : Mem) (bid : BlockId) (g : UInt64)
    (f : Nat → UInt8) (hm : m.blocks bid = some (tblBlock g f)) (c : BitVec 8) :
    readVal tags m bid (Int64.ofInt (c.toNat : Int)) (.const_ i8sTy) =
      some (.int .i8 (BitVec.ofNat IntKind.i8.bits (f c.toNat).toNat)) := by
  have hclt : c.toNat < 256 := c.isLt
  have hoff : (Int64.ofInt (c.toNat : Int)).toInt = (c.toNat : Int) :=
    C99.Proof.int64_ofInt_toInt (by omega) (by omega)
  unfold readVal
  simp only [CTy.unqual, CTy.intKind?, bind, Option.bind, hm, tblBlock,
    show IntKind.i8.align = 1 from rfl, show IntKind.i8.bytes = 1 from rfl,
    Mem.isAligned, hoff, Mem.readBytes, Mem.inBounds, Int.toNat_natCast,
    List.range, List.range.loop, List.map, Nat.add_zero]
  have hlo : (0 : Int) ≤ (c.toNat : Int) := Int.natCast_nonneg _
  have hhi : c.toNat + 1 ≤ 256 := by omega
  have hmod1 : (g.toNat + c.toNat) % 1 = 0 := Nat.mod_one _
  have hpos1 : (1 : Nat) > 0 := by decide
  simp only [hlo, hhi, hmod1, hpos1, hclt, decide_true, beq_self_eq_true, Bool.and_self,
    guard, ↓reduceIte, pure, Pure.pure]
  simp [Mem.decodeInt, Mem.decodeInt.go, IntKind.bytes, IntKind.bits]

theorem validHdNameByte_eq_one_iff (c : UInt8) :
    (validHdNameByte c.toNat == 1) = isValidHdNameByte c := by
  have h : ∀ i < 256, (validHdNameByte i == 1) = isValidHdNameByte (UInt8.ofNat i) := by decide
  have hc := h c.toNat c.toBitVec.isLt
  simpa [UInt8.ofNat_toNat] using hc

theorem validHdValByte_ne_zero_iff (c : UInt8) :
    (validHdValByte c.toNat != 0) = isValidHdValByte c := by
  have h : ∀ i < 256, (validHdValByte i != 0) = isValidHdValByte (UInt8.ofNat i) := by decide
  have hc := h c.toNat c.toBitVec.isLt
  simpa [UInt8.ofNat_toNat] using hc

theorem http_init_facts {gb sb str eb prog env m0 os0}
    (hi : initProg Nghttp3.contractedFiles gb sb str eb = some (prog, env, m0, os0)) :
    (prog.fns "nghttp3_check_header_name" = some httpTU_fn_nghttp3_check_header_name ∧
     prog.fnProtos "nghttp3_check_header_name" = some (.int .i32, [.ptr (.const_ u8sTy), sizeTy], false) ∧
     prog.fns "nghttp3_check_header_value" = some httpTU_fn_nghttp3_check_header_value ∧
     prog.fnProtos "nghttp3_check_header_value" = some (.int .i32, [.ptr (.const_ u8sTy), sizeTy], false) ∧
     prog.fns "is_ws" = some httpTU_fn_is_ws ∧
     prog.fnProtos "is_ws" = some (.int .i32, [u8sTy], false) ∧
     prog.fns "nghttp3_pri_eq" = some httpTU_fn_nghttp3_pri_eq ∧
     prog.fns "expect_response_body" = some httpTU_fn_expect_response_body ∧
     prog.fnProtos "expect_response_body" = some (.int .i32, [.ptr (.const_ httpStateTy)], false) ∧
     prog.fns "check_path_flags" = some httpTU_fn_check_path_flags ∧
     prog.fnProtos "check_path_flags" = some (.int .i32, [.ptr (.const_ httpStateTy)], false) ∧
     prog.fns "nghttp3_http_on_request_headers" = some httpTU_fn_nghttp3_http_on_request_headers ∧
     prog.fns "nghttp3_http_on_response_headers" = some httpTU_fn_nghttp3_http_on_response_headers ∧
     prog.fns "check_authority" = some httpTU_fn_check_authority ∧
     prog.fns "check_scheme" = some httpTU_fn_check_scheme ∧
     prog.fns "check_token" = some httpTU_fn_check_token ∧
     prog.fns "check_path" = some httpTU_fn_check_path ∧
     prog.fns "http_check_nonempty_header_name" = some httpTU_fn_http_check_nonempty_header_name) ∧
    ((∀ f, prog.fnStatics f = contractFnScope f) ∧
     prog.globalEnv = initEnv ∧
     (∀ x, isNgEnum x = false → enumConst? prog.tags x = none) ∧
     sizeofTy prog.tags (.const_ u8sTy) = 1 ∧
     sizeofTy prog.tags (.const_ i8sTy) = 1 ∧
     fieldLayout? prog.tags (.const_ priTy) "urgency" = some (0, u32sTy) ∧
     fieldLayout? prog.tags (.const_ priTy) "inc" = some (4, u8sTy) ∧
     fieldLayout? prog.tags (.structTy "nghttp3_http_state") "content_length" = some (0, i64sTy) ∧
     fieldLayout? prog.tags (.structTy "nghttp3_http_state") "recv_content_length" = some (8, i64sTy) ∧
     fieldLayout? prog.tags (.structTy "nghttp3_http_state") "status_code" = some (24, i32sTy) ∧
     fieldLayout? prog.tags (.structTy "nghttp3_http_state") "flags" = some (28, u32sTy)) ∧
    ∀ m, GlobalsKept os0.errnoBlk m0 m →
      (∃ blk6, m.blocks 6 = some blk6 ∧ blk6.size = 256 ∧
        ∀ c : BitVec 8, readVal prog.tags m 6 (Int64.ofInt (c.toNat : Int)) (.const_ i8sTy) =
          some (.int .i8 (BitVec.ofNat IntKind.i8.bits (validAuthByte c.toNat).toNat))) ∧
      (∃ blk7, m.blocks 7 = some blk7 ∧ blk7.size = 256 ∧
        ∀ c : BitVec 8, readVal prog.tags m 7 (Int64.ofInt (c.toNat : Int)) (.const_ i8sTy) =
          some (.int .i8 (BitVec.ofNat IntKind.i8.bits (validTokenByte c.toNat).toNat))) ∧
      (∃ blk8, m.blocks 8 = some blk8 ∧ blk8.size = 256 ∧
        ∀ c : BitVec 8, readVal prog.tags m 8 (Int64.ofInt (c.toNat : Int)) (.const_ i8sTy) =
          some (.int .i8 (BitVec.ofNat IntKind.i8.bits (validPathByte c.toNat).toNat))) ∧
      (∃ blk9, m.blocks 9 = some blk9 ∧ blk9.size = 256 ∧
        ∀ c : BitVec 8, readVal prog.tags m 9 (Int64.ofInt (c.toNat : Int)) (.const_ i8sTy) =
          some (.int .i8 (BitVec.ofNat IntKind.i8.bits (validHdNameByte c.toNat).toNat))) ∧
      (∃ blk10, m.blocks 10 = some blk10 ∧ blk10.size = 256 ∧
        ∀ c : BitVec 8, readVal prog.tags m 10 (Int64.ofInt (c.toNat : Int)) (.const_ i8sTy) =
          some (.int .i8 (BitVec.ofNat IntKind.i8.bits (validHdValByte c.toNat).toNat))) := by
  rw [init_eq] at hi
  split at hi <;> try contradiction
  rename_i he
  split at hi <;> try contradiction
  rename_i hg0
  split at hi <;> try contradiction
  rename_i hg1
  cases hi
  have hlkP : linked.tags.lookup "nghttp3_pri" = some (.structDef priFields 8) := rfl
  have hlkH : linked.tags.lookup "nghttp3_http_state" = some (.structDef httpStateFields) := rfl
  have hszP : sizeofTy linked.tags priTy = 8 := by
    simp only [sizeofTy, sizeofAux, sizeofStructFields, alignofAux, baseProg_tags_len, hlkP,
      alignUp, IntKind.bytes, IntKind.align, IntKind.bits]; rfl
  have halP : alignofTy linked.tags priTy = 8 := by
    simp only [alignofTy, alignofAux, alignofFields, baseProg_tags_len, hlkP,
      IntKind.align, IntKind.bytes, IntKind.bits]; rfl
  refine ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
    ⟨fun _ => rfl, rfl, baseProg_enumConst_none, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · simp only [sizeofTy, sizeofAux, IntKind.bytes, IntKind.bits]
  · simp only [sizeofTy, sizeofAux, IntKind.bytes, IntKind.bits]
  · simp [fieldLayout?, CTy.unqual, hlkP, findStructField, priFields, memberBit, CTy.bitWidth?, alignofTy, alignUp, IntKind.align, IntKind.bytes, IntKind.bits]
  · simp [fieldLayout?, CTy.unqual, hlkP, findStructField, priFields, memberBit, CTy.bitWidth?, alignofTy, sizeofTy, alignUp, IntKind.align, IntKind.bytes, IntKind.bits]
  · simp [fieldLayout?, CTy.unqual, hlkH, findStructField, httpStateFields, memberBit, CTy.bitWidth?, alignofTy, alignUp, IntKind.align, IntKind.bytes, IntKind.bits]
  · simp [fieldLayout?, CTy.unqual, hlkH, findStructField, httpStateFields, memberBit, CTy.bitWidth?, alignofTy, sizeofTy, alignUp, IntKind.align, IntKind.bytes, IntKind.bits]
  · simp only [fieldLayout?, CTy.unqual, hlkH, findStructField, httpStateFields, memberBit, CTy.bitWidth?, hszP, halP]
    simp [alignofTy, sizeofTy, alignUp, IntKind.align, IntKind.bytes, IntKind.bits]
  · simp only [fieldLayout?, CTy.unqual, hlkH, findStructField, httpStateFields, memberBit, CTy.bitWidth?, hszP, halP]
    simp [alignofTy, sizeofTy, alignUp, IntKind.align, IntKind.bytes, IntKind.bits]
  · intro m kept
    let m0 := initMem eb gb (str 0) he hg0 hg1
    have h6 : m0.blocks 6 = some (tblBlock (gb 4) validAuthByte) := rfl
    have h7 : m0.blocks 7 = some (tblBlock (gb 5) validTokenByte) := rfl
    have h8 : m0.blocks 8 = some (tblBlock (gb 6) validPathByte) := rfl
    have h9 : m0.blocks 9 = some (tblBlock (gb 7) validHdNameByte) := rfl
    have h10 : m0.blocks 10 = some (tblBlock (gb 8) validHdValByte) := rfl
    have hm6 := (kept 6 _ h6 (by decide) rfl).trans h6
    have hm7 := (kept 7 _ h7 (by decide) rfl).trans h7
    have hm8 := (kept 8 _ h8 (by decide) rfl).trans h8
    have hm9 := (kept 9 _ h9 (by decide) rfl).trans h9
    have hm10 := (kept 10 _ h10 (by decide) rfl).trans h10
    exact ⟨⟨_, hm6, rfl, readVal_i8_tbl linked.tags m 6 (gb 4) validAuthByte hm6⟩,
      ⟨_, hm7, rfl, readVal_i8_tbl linked.tags m 7 (gb 5) validTokenByte hm7⟩,
      ⟨_, hm8, rfl, readVal_i8_tbl linked.tags m 8 (gb 6) validPathByte hm8⟩,
      ⟨_, hm9, rfl, readVal_i8_tbl linked.tags m 9 (gb 7) validHdNameByte hm9⟩,
      ⟨_, hm10, rfl, readVal_i8_tbl linked.tags m 10 (gb 8) validHdValByte hm10⟩⟩

theorem rcbuf_get_buf_link {gb sb str eb prog env m0 os0}
    (hi : initProg Nghttp3.contractedFiles gb sb str eb = some (prog, env, m0, os0)) :
    prog.fns "nghttp3_rcbuf_get_buf" = some rcbufTU_fn_nghttp3_rcbuf_get_buf ∧
    prog.fnProtos "nghttp3_rcbuf_get_buf" =
      some (.typedef "nghttp3_vec" (.structTy "nghttp3_vec"), [.ptr (.const_ rcbufTy)], false) ∧
    prog.tags.lookup "nghttp3_vec" = some (.structDef [("base", .ptr u8Ty), ("len", sizeTy)]) ∧
    sizeofTy prog.tags (.typedef "nghttp3_vec" (.structTy "nghttp3_vec")) = 16 ∧
    alignofTy prog.tags (.typedef "nghttp3_vec" (.structTy "nghttp3_vec")) = 8 ∧
    fieldLayout? prog.tags (.structTy "nghttp3_rcbuf") "base" = some (8, .ptr u8sTy) ∧
    fieldLayout? prog.tags (.structTy "nghttp3_rcbuf") "len" = some (16, sizeTy) := by
  rw [init_eq] at hi
  split at hi <;> try contradiction
  split at hi <;> try contradiction
  split at hi <;> try contradiction
  cases hi
  have hlkV : linked.tags.lookup "nghttp3_vec" = some (.structDef vecFields) := rfl
  have hlkR : linked.tags.lookup "nghttp3_rcbuf" = some (.structDef rcbufFields) := rfl
  have hlen : linked.tags.length = 69 := baseProg_tags_len
  refine ⟨rfl, rfl, rfl, ?_, ?_, ?_, ?_⟩
  · simp only [sizeofTy, sizeofAux, sizeofStructFields, alignofAux, hlen, hlkV,
      alignUp, IntKind.bytes, IntKind.align, IntKind.bits]; rfl
  · simp only [alignofTy, alignofAux, alignofFields, hlen, hlkV,
      IntKind.align, IntKind.bytes, IntKind.bits]; rfl
  · simp [fieldLayout?, CTy.unqual, hlkR, findStructField, rcbufFields, memberBit, CTy.bitWidth?, alignofTy, sizeofTy, alignUp]
  · simp [fieldLayout?, CTy.unqual, hlkR, findStructField, rcbufFields, memberBit, CTy.bitWidth?, alignofTy, sizeofTy, alignUp, IntKind.align, IntKind.bytes, IntKind.bits]

theorem wave6_protos {gb sb str eb prog env m0 os0}
    (hi : initProg Nghttp3.contractedFiles gb sb str eb = some (prog, env, m0, os0)) :
    (prog.fnProtos "nghttp3_range_init" = some (.void, [.ptr rangeTy, u64Ty, u64Ty], false) ∧
     prog.fnProtos "nghttp3_range_len" = some (u64Ty, [.ptr (.const_ rangeTy)], false) ∧
     prog.fnProtos "nghttp3_range_eq" = some (.int .i32, [.ptr (.const_ rangeTy), .ptr (.const_ rangeTy)], false) ∧
     prog.fnProtos "nghttp3_range_not_after" = some (.int .i32, [.ptr (.const_ rangeTy), .ptr (.const_ rangeTy)], false) ∧
     prog.fnProtos "nghttp3_opl_init" = some (.void, [.ptr oplTy], false) ∧
     prog.fnProtos "nghttp3_opl_clear" = some (.void, [.ptr oplTy], false) ∧
     prog.fnProtos "nghttp3_opl_pop" = some (.ptr oplEntryTy, [.ptr oplTy], false) ∧
     prog.fnProtos "nghttp3_opl_push" = some (.void, [.ptr oplTy, .ptr oplEntryTy], false) ∧
     prog.fnProtos "nghttp3_cpymem" = some (.ptr u8Ty, [.ptr u8Ty, .ptr (.const_ u8Ty), sizeTy], false) ∧
     prog.fnProtos "nghttp3_downcase" = some (.void, [.ptr u8Ty, sizeTy], false) ∧
     prog.fnProtos "nghttp3_pri_eq" = some (.int .i32, [.ptr (.const_ priTy), .ptr (.const_ priTy)], false)) ∧
    (prog.fns "nghttp3_buf_cap" = some bufTU_fn_nghttp3_buf_cap ∧
     prog.fnProtos "nghttp3_buf_cap" = some (sizeTy, [.ptr (.const_ bufTy)], false) ∧
     prog.fns "nghttp3_buf_offset" = some bufTU_fn_nghttp3_buf_offset ∧
     prog.fnProtos "nghttp3_buf_offset" = some (sizeTy, [.ptr (.const_ bufTy)], false) ∧
     prog.fns "nghttp3_vec_len_uvarint" = some vecTU_fn_nghttp3_vec_len_uvarint ∧
     prog.fnProtos "nghttp3_vec_len_uvarint" =
       some (.int .i32, [.ptr u64Ty, .ptr (.const_ (CTy.typedef "nghttp3_vec" (.structTy "nghttp3_vec"))), sizeTy], false) ∧
     prog.fnProtos "nghttp3_ord_stream_id" = some (u64Ty, [.typedef "int64_t" (.int .i64)], false) ∧
     prog.fnProtos "nghttp3_callbacks_convert_to_latest" =
       some (.ptr (.const_ callbacksTy), [.ptr callbacksTy, .int .i32, .ptr (.const_ callbacksTy)], false) ∧
     prog.fnProtos "nghttp3_callbacks_convert_to_old" =
       some (.void, [.int .i32, .ptr callbacksTy, .ptr (.const_ callbacksTy)], false) ∧
     prog.fnProtos "nghttp3_ratelim_init" = some (.void, [.ptr ratelimTy, u64sTy, u64sTy, tstampTy], false) ∧
     prog.fnProtos "nghttp3_ratelim_drain" = some (.int .i32, [.ptr ratelimTy, u64sTy, tstampTy], false)) ∧
    (prog.fnProtos "nghttp3_ringbuf_full" = some (.int .i32, [.ptr (.const_ ringbufTy)], false) ∧
     prog.fnProtos "nghttp3_ringbuf_resize" = some (.void, [.ptr ringbufTy, sizeTy], false) ∧
     prog.fnProtos "nghttp3_ringbuf_pop_back" = some (.void, [.ptr ringbufTy], false) ∧
     prog.fnProtos "nghttp3_ringbuf_pop_front" = some (.void, [.ptr ringbufTy], false) ∧
     prog.fnProtos "nghttp3_ringbuf_get" = some (.ptr .void, [.ptr ringbufTy, sizeTy], false) ∧
     prog.fnProtos "nghttp3_ringbuf_push_front" = some (.ptr .void, [.ptr ringbufTy], false) ∧
     prog.fnProtos "nghttp3_ringbuf_push_back" = some (.ptr .void, [.ptr ringbufTy], false) ∧
     prog.fnProtos "nghttp3_ringbuf_free" = some (.void, [.ptr ringbufTy], false) ∧
     prog.fns "nghttp3_mem_free" = some memTU_fn_nghttp3_mem_free ∧
     prog.fnProtos "nghttp3_mem_free" = some (.void, [.ptr (.const_ memTy), .ptr .void], false) ∧
     LibGlobals os0.errnoBlk m0 5) := by
  rw [init_eq] at hi
  split at hi <;> try contradiction
  rename_i he
  split at hi <;> try contradiction
  rename_i hg0
  split at hi <;> try contradiction
  rename_i hg1
  cases hi
  exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      ⟨tblBlock (gb 3) downcaseByte, rfl, by decide, rfl⟩⟩⟩

theorem wave7_protos {gb sb str eb prog env m0 os0}
    (hi : initProg Nghttp3.contractedFiles gb sb str eb = some (prog, env, m0, os0)) :
    (prog.fnProtos "nghttp3_range_cut" =
       some (.void, [.ptr rangeTy, .ptr rangeTy, .ptr (.const_ rangeTy), .ptr (.const_ rangeTy)], false) ∧
     prog.fnProtos "nghttp3_range_intersect" =
       some (rangeTy, [.ptr (.const_ rangeTy), .ptr (.const_ rangeTy)], false) ∧
     prog.fnProtos "nghttp3_ringbuf_init" =
       some (.int .i32, [.ptr ringbufTy, sizeTy, sizeTy, .ptr (.const_ memTy)], false) ∧
     prog.fnProtos "nghttp3_ringbuf_reserve" =
       some (.int .i32, [.ptr ringbufTy, sizeTy], false) ∧
     prog.fnProtos "default_malloc" = some (.ptr .void, [sizeTy, .ptr .void], false) ∧
     prog.fnProtos "default_free" = some (.void, [.ptr .void, .ptr .void], false) ∧
     prog.fnProtos "malloc" = some (.ptr .void, [.int .u64], false) ∧
     prog.fnProtos "free" = some (.void, [.ptr .void], false) ∧
     prog.fnProtos "nghttp3_rcbuf_new2" =
       some (.int .i32, [.ptr (.ptr rcbufTy), .ptr (.const_ u8sTy), sizeTy, .ptr (.const_ memTy)], false)) ∧
    (prog.fns "nghttp3_buf_wrap_init" = some bufTU_fn_nghttp3_buf_wrap_init ∧
     prog.fnProtos "nghttp3_buf_wrap_init" = some (.void, [.ptr bufTy, .ptr u8Ty, sizeTy], false) ∧
     prog.fns "nghttp3_buf_swap" = some bufTU_fn_nghttp3_buf_swap ∧
     prog.fnProtos "nghttp3_buf_swap" = some (.void, [.ptr bufTy, .ptr bufTy], false) ∧
     prog.fns "nghttp3_typed_buf_init" = some bufTU_fn_nghttp3_typed_buf_init ∧
     prog.fns "nghttp3_typed_buf_shared_init" = some bufTU_fn_nghttp3_typed_buf_shared_init) ∧
    (prog.fns "__assert_fail" = none ∧
     prog.fns "nghttp3_unreachable_fail" = none ∧
     (∀ f, prog.fnStatics f = contractFnScope f) ∧
     prog.globalEnv = initEnv ∧
     (∀ x, isNgEnum x = false → enumConst? prog.tags x = none)) := by
  rw [init_eq] at hi
  split at hi <;> try contradiction
  split at hi <;> try contradiction
  split at hi <;> try contradiction
  cases hi
  exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
    ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩,
    ⟨rfl, rfl, fun _ => rfl, rfl, baseProg_enumConst_none⟩⟩

end Nghttp3.Proof

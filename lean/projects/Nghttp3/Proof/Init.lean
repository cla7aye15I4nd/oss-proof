import Nghttp3.Safety
import VCGen.Call

set_option maxRecDepth 20000

namespace Nghttp3.Proof

open Nghttp3.Err Nghttp3.Debug Nghttp3.Vec Nghttp3.Mem Nghttp3.Buf Nghttp3.Range Nghttp3.Opl Nghttp3.Str Nghttp3.Conv Nghttp3.Lib.Settings Nghttp3.Lib.Ringbuf Nghttp3.Lib.Rcbuf Nghttp3.Lib.Callbacks Nghttp3.Lib.Ratelim C99 Machine C99.Sem C99.Spec Nghttp3.Spec Nghttp3.Version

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
abbrev u8Ty := CTy.typedef "uint8_t" (.int .u8)
abbrev u64Ty := CTy.typedef "uint64_t" (.int .u64)
abbrev u8sTy := CTy.typedef "uint8_t" (CTy.typedef "__uint8_t" (.int .u8))
abbrev i32sTy := CTy.typedef "int32_t" (CTy.typedef "__int32_t" (.int .i32))
abbrev u32sTy := CTy.typedef "uint32_t" (CTy.typedef "__uint32_t" (.int .u32))
abbrev i64sTy := CTy.typedef "int64_t" (CTy.typedef "__int64_t" (.int .i64))
abbrev u64sTy := CTy.typedef "uint64_t" (CTy.typedef "__uint64_t" (.int .u64))
abbrev tstampTy := CTy.typedef "nghttp3_tstamp" u64sTy
abbrev qpackStratTy := CTy.typedef "nghttp3_qpack_indexing_strat" (.enumTy "nghttp3_qpack_indexing_strat")
abbrev inibufTy := CTy.const_ u8Ty
abbrev downcaseTblTy := CTy.array (.const_ u8Ty) (some 256)

def downcaseByte (b : Nat) : UInt8 :=
  if 0x41 ≤ b ∧ b ≤ 0x5A then UInt8.ofNat (b + 0x20) else UInt8.ofNat b
private abbrev baseProg := progOfTUs Nghttp3.contractedFiles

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

private theorem baseProg_tags_eq : baseProg.tags =
    [("nghttp3_info", .structDef fields), ("nghttp3_mem", .structDef memFields),
     ("nghttp3_vec", .structDef vecFields), ("nghttp3_buf", .structDef bufFields),
     ("nghttp3_range", .structDef rangeFields), ("nghttp3_opl_entry", .structDef oplEntryFields),
     ("nghttp3_opl", .structDef oplFields), ("nghttp3_vec", .structDef vecFieldsS),
     ("nghttp3_qpack_indexing_strat", .enumDef qpackStratItems true),
     ("nghttp3_settings", .structDef settingsFields),
     ("nghttp3_mem", .structDef memFields),
     ("nghttp3_ringbuf", .structDef ringbufFields),
     ("nghttp3_mem", .structDef memFields),
     ("nghttp3_vec", .structDef vecFieldsS),
     ("nghttp3_rcbuf", .structDef rcbufFields),
     ("nghttp3_vec", .structDef vecFieldsS),
     ("nghttp3_qpack_indexing_strat", .enumDef qpackStratItems true),
     ("nghttp3_settings", .structDef settingsFields),
     ("nghttp3_proto_settings", .structDef protoSettingsFields),
     ("nghttp3_callbacks", .structDef callbacksFields),
     ("nghttp3_ratelim", .structDef ratelimFields)] := rfl

def isNgEnum (x : String) : Bool :=
  x == "NGHTTP3_QPACK_INDEXING_STRAT_NONE" || x == "NGHTTP3_QPACK_INDEXING_STRAT_EAGER"

private theorem baseProg_enumConst_none (x : String) (hx : isNgEnum x = false) :
    enumConst? baseProg.tags x = none := by
  rw [baseProg_tags_eq]
  simp only [isNgEnum, Bool.or_eq_false_iff] at hx
  have h1 : ("NGHTTP3_QPACK_INDEXING_STRAT_NONE" == x) = false :=
    beq_false_of_ne fun h => by subst h; cases hx.1
  have h2 : ("NGHTTP3_QPACK_INDEXING_STRAT_EAGER" == x) = false :=
    beq_false_of_ne fun h => by subst h; cases hx.2
  simp only [enumConst?, enumConst?.scan, Option.getD, h1, h2, Bool.false_eq_true, ↓reduceIte]

private theorem object_size : max 1 (sizeofTy baseProg.tags (resolveDeclTy versionTU_global_version.ty versionTU_global_version.init?)) = 16 := by
  simp only [sizeofTy, sizeofAux, sizeofStructFields, alignofAux,
    resolveDeclTy, versionTU_global_version,
    show baseProg.tags.length = 21 from rfl,
    show baseProg.tags.lookup "nghttp3_info" = some (.structDef fields) from rfl,
    alignUp, IntKind.bytes, IntKind.align, IntKind.bits]
  rfl

private theorem object_align : max 1 (alignofTy baseProg.tags (resolveDeclTy versionTU_global_version.ty versionTU_global_version.init?)) = 8 := by
  simp only [alignofTy, alignofAux, alignofFields, resolveDeclTy, versionTU_global_version,
    show baseProg.tags.length = 21 from rfl,
    show baseProg.tags.lookup "nghttp3_info" = some (.structDef fields) from rfl,
    IntKind.align, IntKind.bytes, IntKind.bits]
  rfl

private theorem mem_object_size : max 1 (sizeofTy baseProg.tags (resolveDeclTy memTU_global_mem_default.ty memTU_global_mem_default.init?)) = 40 := by
  simp only [sizeofTy, sizeofAux, sizeofStructFields, alignofAux,
    resolveDeclTy, memTU_global_mem_default,
    show baseProg.tags.length = 21 from rfl,
    show baseProg.tags.lookup "nghttp3_mem" = some (.structDef memFields) from rfl,
    alignUp]
  rfl

private theorem mem_object_align : max 1 (alignofTy baseProg.tags (resolveDeclTy memTU_global_mem_default.ty memTU_global_mem_default.init?)) = 8 := by
  simp only [alignofTy, alignofAux, alignofFields, resolveDeclTy, memTU_global_mem_default,
    show baseProg.tags.length = 21 from rfl,
    show baseProg.tags.lookup "nghttp3_mem" = some (.structDef memFields) from rfl]
  rfl

private theorem inibuf_object_size : max 1 (sizeofTy baseProg.tags (resolveDeclTy bufTU_global_inibuf.ty bufTU_global_inibuf.init?)) = 1 := by
  simp only [sizeofTy, sizeofAux, resolveDeclTy, bufTU_global_inibuf, IntKind.bytes, IntKind.bits]
  rfl

private theorem inibuf_object_align : max 1 (alignofTy baseProg.tags (resolveDeclTy bufTU_global_inibuf.ty bufTU_global_inibuf.init?)) = 1 := by
  simp only [alignofTy, alignofAux, resolveDeclTy, bufTU_global_inibuf, IntKind.align, IntKind.bytes, IntKind.bits]
  rfl

private theorem downcaseTbl_object_size : max 1 (sizeofTy baseProg.tags (resolveDeclTy strTU_global_nghttp3_downcase_tbl.ty strTU_global_nghttp3_downcase_tbl.init?)) = 256 := by
  simp only [sizeofTy, sizeofAux, resolveDeclTy, strTU_global_nghttp3_downcase_tbl, IntKind.bytes, IntKind.bits]
  rfl

private theorem downcaseTbl_object_align : max 1 (alignofTy baseProg.tags (resolveDeclTy strTU_global_nghttp3_downcase_tbl.ty strTU_global_nghttp3_downcase_tbl.init?)) = 1 := by
  simp only [alignofTy, alignofAux, resolveDeclTy, strTU_global_nghttp3_downcase_tbl, IntKind.align, IntKind.bytes, IntKind.bits]
  rfl

private def downcaseTblBytes : List MemByte :=
  (List.range 256).map fun i => .byte (downcaseByte i)

private theorem downcaseTblBytes_len : downcaseTblBytes.length = 256 := by
  simp [downcaseTblBytes]

private theorem downcaseTblBytes_get (i : Nat) (hi : i < 256) :
    downcaseTblBytes[i]? = some (.byte (downcaseByte i)) := by
  simp [downcaseTblBytes, List.getElem?_range hi]

private theorem mem_eq_of {m1 m2 : Mem}
    (hb : ∀ x, m1.blocks x = m2.blocks x) (hn : m1.nextBlock = m2.nextBlock) : m1 = m2 := by
  cases m1; cases m2; simp only [Mem.mk.injEq]; exact ⟨funext hb, hn⟩

/-- The initialized blocks for errno, version, its string, mem_default, inibuf, and downcase_tbl are allocated in order. -/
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
private abbrev downcaseTblRawMem (m : Mem) (g : UInt64) :=
  (m.alloc 256 1 .rw .global g (fun _ => .byte 0) (by decide) (by decide) (Nat.mod_one _)).2
private abbrev downcaseTblMem (m : Mem) (g : UInt64) :=
  (m.alloc 256 1 .ro .global g
    (fun i => if i < 256 then .byte (downcaseByte i) else .byte 0)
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

private def initMem (e g0 g1 g2 g3 s : UInt64) (he : e.toNat % 4 = 0)
    (hg0 : g0.toNat % 8 = 0) (hg1 : g1.toNat % 8 = 0) : Mem :=
  downcaseTblMem (inibufMem e g0 g1 g2 s he hg0 hg1) g3

private abbrev versionEnv : Env := [("version", 1, versionTy), ("errno", 0, .int .i32)]
private abbrev memEnv : Env := [("mem_default", 3, memTy), ("version", 1, versionTy), ("errno", 0, .int .i32)]
private abbrev bufEnv : Env := [("inibuf", 4, inibufTy), ("mem_default", 3, memTy), ("version", 1, versionTy), ("errno", 0, .int .i32)]
private abbrev initEnv : Env := [("nghttp3_downcase_tbl", 5, downcaseTblTy), ("inibuf", 4, inibufTy), ("mem_default", 3, memTy), ("version", 1, versionTy), ("errno", 0, .int .i32)]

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

private abbrev linked : Prog := { baseProg with
  globalEnv := initEnv
  fnStatics := fun _ => [] }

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

private theorem initStatics_all_noStatic (sb str : Nat → UInt64) (p : Prog) (gEnv : Env)
    (ni nStr : Nat) (m : Mem) (acc : List (String × Env)) (fns : List FnDef)
    (h : fns.all (fun f => stmtNoStatic f.body) = true) :
    initProg.initStatics sb str p gEnv ni nStr m acc fns =
      some (fns.foldl (fun a f => (f.name, []) :: a) acc, m) :=
  initStatics_all_empty sb str p gEnv ni nStr m acc fns (fun f hf =>
    stmtNoStatic_sound f.body (List.all_eq_true.mp h f hf))

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

private theorem init_eq (gb sb str : Nat → UInt64) (eb : UInt64) :
    initProg Nghttp3.contractedFiles gb sb str eb =
      if he : eb.toNat % 4 = 0 then
        if hg0 : (gb 0).toNat % 8 = 0 then
          if hg1 : (gb 1).toNat % 8 = 0 then some
            (linked, initEnv, initMem eb (gb 0) (gb 1) (gb 2) (gb 3) (str 0) he hg0 hg1, {errnoBlk := 0})
          else none
        else none
      else none := by
  conv =>
    lhs
    unfold initProg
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
        pure ((strTU_global_nghttp3_downcase_tbl.name, b4, ty4) :: (bufTU_global_inibuf.name, b3, ty3) :: (memTU_global_mem_default.name, b2, ty2) :: (versionTU_global_version.name, b, ty) :: [("errno", 0, .int .i32)], m4, ns4))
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
        have hdtbl_bytes :
            (strTU_vals_nghttp3_downcase_tbl.toList.flatMap
              fun v => Mem.encodeInt .u8 (BitVec.ofInt IntKind.u8.bits v)) = downcaseTblBytes := by
          decide
        have hdtbl : allocVarInit baseProg bufEnv (inibufMem eb (gb 0) (gb 1) (gb 2) (str 0) he hg0 hg1)
            gb str 3 1 strTU_global_nghttp3_downcase_tbl =
            some (5, downcaseTblTy, initMem eb (gb 0) (gb 1) (gb 2) (gb 3) (str 0) he hg0 hg1, 1) := by
          unfold allocVarInit
          dsimp only
          rw [downcaseTbl_object_size, downcaseTbl_object_align]
          let m_pre := inibufMem eb (gb 0) (gb 1) (gb 2) (str 0) he hg0 hg1
          let m_raw := downcaseTblRawMem m_pre (gb 3)
          conv =>
            lhs
            arg 1
            change (if _h : (gb 3).toNat % 1 = 0 then some (5, m_raw) else none)
            rw [dite_eq_left (Nat.mod_one _)]
          dsimp only [bind, Option.bind, strTU_global_nghttp3_downcase_tbl, resolveDeclTy]
          have hwi : writeInitVal baseProg bufEnv m_raw str 5 0 downcaseTblTy
              (.intSeq .hex strTU_vals_nghttp3_downcase_tbl) 1 =
              (m_raw.writeBytes 5 0 downcaseTblBytes).map (·, 1) := by
            unfold writeInitVal
            dsimp only [CTy.unqual, CTy.arrayLeafIntKind?]
            rw [hdtbl_bytes]
          rw [hwi]
          let m_rw : Mem :=
            (m_pre.alloc 256 1 .rw .global (gb 3)
              (fun i => if i < 256 then .byte (downcaseByte i) else .byte 0)
              (by decide) (by decide) (Nat.mod_one _)).2
          let blk5_zero : Block :=
            { size := 256, align := 1, perm := .rw, kind := .global, baseAddr := gb 3,
              bytes := fun _ => .byte 0, sizeLt := by decide, alignPos := by decide,
              baseAligned := Nat.mod_one _ }
          let blk5_rw : Block :=
            { size := 256, align := 1, perm := .rw, kind := .global, baseAddr := gb 3,
              bytes := fun i => if i < 256 then .byte (downcaseByte i) else .byte 0,
              sizeLt := by decide, alignPos := by decide, baseAligned := Nat.mod_one _ }
          have hwb5 : m_raw.writeBytes 5 0 downcaseTblBytes = some m_rw := by
            unfold Mem.writeBytes
            split
            · rename_i hnone
              have h5 : m_raw.blocks 5 = some blk5_zero := rfl
              rw [h5] at hnone; cases hnone
            · rename_i blk hsome
              have h5 : m_raw.blocks 5 = some blk5_zero := rfl
              rw [h5] at hsome; injection hsome with hbeq; subst hbeq
              simp only [blk5_zero, Mem.inBounds, downcaseTblBytes_len,
                show (0 : Int64).toInt = 0 from rfl, Int.toNat_zero, Nat.zero_add,
                beq_self_eq_true, show (0 : Int) ≤ 0 from by decide,
                show (256 : Nat) ≤ 256 from Nat.le_refl 256, decide_true, Bool.and_self, ↓reduceIte]
              congr 1
              apply mem_eq_of
              · intro x
                by_cases hx : x = 5
                · subst hx
                  have h5_rw : m_rw.blocks 5 = some blk5_rw := rfl
                  simp only [beq_self_eq_true, ↓reduceIte, h5_rw, blk5_rw,
                    Option.some.injEq, Block.mk.injEq, true_and]
                  funext i
                  by_cases hi : i < 256
                  · simp only [Nat.zero_le, true_and, hi, ↓reduceIte, Nat.sub_zero,
                      downcaseTblBytes_get i hi, Option.getD_some]
                  · simp only [Nat.zero_le, true_and, hi, ↓reduceIte]
                · have hxf : (x == 5) = false := beq_false_of_ne hx
                  simp only [hxf, Bool.false_eq_true, ↓reduceIte]
                  have hl : m_raw.blocks x = m_pre.blocks x := by
                    change (if x == 5 then _ else m_pre.blocks x) = _; simp [hxf]
                  have hr : m_rw.blocks x = m_pre.blocks x := by
                    change (if x == 5 then _ else m_pre.blocks x) = _; simp [hxf]
                  exact hl.trans hr.symm
              · rfl
          rw [hwb5]
          dsimp only [Option.map, CTy.isReadOnly, pure, Pure.pure]
          congr 1
          simp only [Prod.mk.injEq, true_and, and_true]
          apply mem_eq_of
          · intro x
            by_cases hx : x = 5
            · subst hx; rfl
            · have hxf : (x == 5) = false := beq_false_of_ne hx
              have hxrw : m_rw.blocks x = m_pre.blocks x := by
                change (if x == 5 then _ else m_pre.blocks x) = _; simp [hxf]
              change (if x == 5 then _ else m_rw.blocks x) =
                (if x == 5 then _ else m_pre.blocks x)
              simp [hxf, hxrw]
          · rfl
        conv =>
          lhs
          arg 1
          change (allocVarInit baseProg bufEnv (inibufMem eb (gb 0) (gb 1) (gb 2) (str 0) he hg0 hg1) gb str 3 1 strTU_global_nghttp3_downcase_tbl >>= _)
          rw (config := {transparency := .all}) [hdtbl]
          dsimp only [bind, Option.bind, pure, Pure.pure, strTU_global_nghttp3_downcase_tbl]
        dsimp only [bind, Option.bind, memTU_global_mem_default, versionTU_global_version]
        rw [show [("nghttp3_downcase_tbl", 5, downcaseTblTy), ("inibuf", 4, inibufTy),
          ("mem_default", 3, CTy.typedef "nghttp3_mem" (CTy.structTy "nghttp3_mem")),
          ("version", 1, CTy.typedef "nghttp3_info" (CTy.structTy "nghttp3_info")),
          ("errno", 0, CTy.int IntKind.i32)] = initEnv from rfl]
        rw [initStatics_all_noStatic sb str (progOfTUs Nghttp3.contractedFiles) initEnv 0 1
          (initMem eb (gb 0) (gb 1) (gb 2) (gb 3) (str 0) he hg0 hg1) [] _ (by decide)]
        simp only [pure, Pure.pure, Option.some.injEq, Prod.mk.injEq, linked, baseProg,
          and_true]
        congr 1
        funext k
        exact lookup_empty_foldl [] _ (fun _ => rfl) k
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
  let m0 := initMem eb (gb 0) (gb 1) (gb 2) (gb 3) (str 0) he hg0 hg1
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
    prog.fns = (progOfTUs Nghttp3.contractedFiles).fns ∧
    prog.fnProtos = (progOfTUs Nghttp3.contractedFiles).fnProtos := by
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
      show linked.tags.length = 21 from rfl,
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
  let m0 := initMem eb (gb 0) (gb 1) (gb 2) (gb 3) (str 0) he hg0 hg1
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
      show linked.tags.length = 21 from rfl,
      show linked.tags.lookup "nghttp3_buf" = some (.structDef bufFields) from rfl,
      alignUp]
    rfl
  · simp only [alignofTy, alignofAux, alignofFields,
      show linked.tags.length = 21 from rfl,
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
    let m0 := initMem eb (gb 0) (gb 1) (gb 2) (gb 3) (str 0) he hg0 hg1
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
    | 1 => simp [initMem, inibufMem, markRo, memDefaultMem, versionMem] at hb0; cases hb0; cases hsz
    | 2 => simp [initMem, inibufMem, markRo, memDefaultMem, versionMem] at hb0; cases hb0; cases hsz
    | 3 => simp [initMem, inibufMem, markRo, memDefaultMem, versionMem] at hb0; cases hb0; cases hsz
    | 4 => exact hp
    | 5 =>
      have h5 : (initMem eb (gb 0) (gb 1) (gb 2) (gb 3) (str 0) he hg0 hg1).blocks 5 =
          some { size := 256, align := 1, perm := .ro, kind := .global, baseAddr := gb 3,
                 bytes := fun i => if i < 256 then .byte (downcaseByte i) else .byte 0,
                 sizeLt := by decide, alignPos := by decide, baseAligned := Nat.mod_one _ } := rfl
      rw [h5] at hb0; injection hb0 with h5eq; subst h5eq; cases hsz
    | n + 6 =>
      have hnb : (initMem eb (gb 0) (gb 1) (gb 2) (gb 3) (str 0) he hg0 hg1).nextBlock = 6 := rfl
      have hfresh := (initMem eb (gb 0) (gb 1) (gb 2) (gb 3) (str 0) he hg0 hg1).fresh (n + 6) (by rw [hnb]; exact Nat.le_add_left 6 n)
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
      show linked.tags.length = 21 from rfl,
      show linked.tags.lookup "nghttp3_range" = some (.structDef rangeFields) from rfl,
      alignUp, IntKind.bytes, IntKind.align, IntKind.bits]
    rfl
  · simp only [alignofTy, alignofAux, alignofFields,
      show linked.tags.length = 21 from rfl,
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
      show linked.tags.length = 21 from rfl,
      show linked.tags.lookup "nghttp3_opl" = some (.structDef oplFields) from rfl,
      alignUp]
    rfl
  · simp only [alignofTy, alignofAux, alignofFields,
      show linked.tags.length = 21 from rfl,
      show linked.tags.lookup "nghttp3_opl" = some (.structDef oplFields) from rfl]
    rfl
  · simp [fieldLayout?, CTy.unqual, show linked.tags.lookup "nghttp3_opl" = some (.structDef oplFields) from rfl,
      findStructField, oplFields, memberBit, CTy.bitWidth?, alignofTy, alignUp]
  · simp only [sizeofTy, sizeofAux, sizeofStructFields, alignofAux,
      show linked.tags.length = 21 from rfl,
      show linked.tags.lookup "nghttp3_opl_entry" = some (.structDef oplEntryFields) from rfl,
      alignUp]
    rfl
  · simp only [alignofTy, alignofAux, alignofFields,
      show linked.tags.length = 21 from rfl,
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
    let m0 := initMem eb (gb 0) (gb 1) (gb 2) (gb 3) (str 0) he hg0 hg1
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
    ((∀ f, prog.fnStatics f = []) ∧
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
     (∀ f, prog.fnStatics f = []) ∧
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
  have hlen : linked.tags.length = 21 := rfl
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
  have hlen : linked.tags.length = 21 := rfl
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
     (∀ f, prog.fnStatics f = []) ∧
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
  have hlen : linked.tags.length = 21 := rfl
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
     (∀ f, prog.fnStatics f = []) ∧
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
  have hlen : linked.tags.length = 21 := rfl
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
     prog.fns "nghttp3_min_unsigned_long_int" = some ratelimTU_fn_nghttp3_min_unsigned_long_int ∧
     prog.fnProtos "nghttp3_min_unsigned_long_int" = some (.int .u64, [.int .u64, .int .u64], false) ∧
     prog.fns "__assert_fail" = none ∧
     (∀ f, prog.fnStatics f = []) ∧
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
  have hlen : linked.tags.length = 21 := rfl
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

end Nghttp3.Proof

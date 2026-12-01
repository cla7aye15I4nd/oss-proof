import Nghttp3.Safety
import VCGen.Call

namespace Nghttp3.Proof

open Nghttp3.Err Nghttp3.Debug Nghttp3.Vec Nghttp3.Mem Nghttp3.Buf Nghttp3.Range Nghttp3.Opl C99 Machine C99.Sem C99.Spec Nghttp3.Spec Nghttp3.Version

abbrev versionTy := CTy.typedef "nghttp3_info" (.structTy "nghttp3_info")
abbrev memTy := CTy.typedef "nghttp3_mem" (.structTy "nghttp3_mem")
abbrev bufTy := CTy.typedef "nghttp3_buf" (.structTy "nghttp3_buf")
abbrev rangeTy := CTy.typedef "nghttp3_range" (.structTy "nghttp3_range")
abbrev oplEntryTy := CTy.typedef "nghttp3_opl_entry" (.structTy "nghttp3_opl_entry")
abbrev oplTy := CTy.typedef "nghttp3_opl" (.structTy "nghttp3_opl")
abbrev u8Ty := CTy.typedef "uint8_t" (.int .u8)
abbrev u64Ty := CTy.typedef "uint64_t" (.int .u64)
abbrev inibufTy := CTy.const_ u8Ty
private abbrev baseProg := progOfTUs Nghttp3.allFiles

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

private theorem object_size : max 1 (sizeofTy baseProg.tags (resolveDeclTy versionTU_global_version.ty versionTU_global_version.init?)) = 16 := by
  simp only [sizeofTy, sizeofAux, sizeofStructFields, alignofAux,
    resolveDeclTy, versionTU_global_version,
    show baseProg.tags.length = 7 from rfl,
    show baseProg.tags.lookup "nghttp3_info" = some (.structDef fields) from rfl,
    alignUp, IntKind.bytes, IntKind.align, IntKind.bits]
  rfl

private theorem object_align : max 1 (alignofTy baseProg.tags (resolveDeclTy versionTU_global_version.ty versionTU_global_version.init?)) = 8 := by
  simp only [alignofTy, alignofAux, alignofFields, resolveDeclTy, versionTU_global_version,
    show baseProg.tags.length = 7 from rfl,
    show baseProg.tags.lookup "nghttp3_info" = some (.structDef fields) from rfl,
    IntKind.align, IntKind.bytes, IntKind.bits]
  rfl

private theorem mem_object_size : max 1 (sizeofTy baseProg.tags (resolveDeclTy memTU_global_mem_default.ty memTU_global_mem_default.init?)) = 40 := by
  simp only [sizeofTy, sizeofAux, sizeofStructFields, alignofAux,
    resolveDeclTy, memTU_global_mem_default,
    show baseProg.tags.length = 7 from rfl,
    show baseProg.tags.lookup "nghttp3_mem" = some (.structDef memFields) from rfl,
    alignUp]
  rfl

private theorem mem_object_align : max 1 (alignofTy baseProg.tags (resolveDeclTy memTU_global_mem_default.ty memTU_global_mem_default.init?)) = 8 := by
  simp only [alignofTy, alignofAux, alignofFields, resolveDeclTy, memTU_global_mem_default,
    show baseProg.tags.length = 7 from rfl,
    show baseProg.tags.lookup "nghttp3_mem" = some (.structDef memFields) from rfl]
  rfl

private theorem inibuf_object_size : max 1 (sizeofTy baseProg.tags (resolveDeclTy bufTU_global_inibuf.ty bufTU_global_inibuf.init?)) = 1 := by
  simp only [sizeofTy, sizeofAux, resolveDeclTy, bufTU_global_inibuf, IntKind.bytes, IntKind.bits]
  rfl

private theorem inibuf_object_align : max 1 (alignofTy baseProg.tags (resolveDeclTy bufTU_global_inibuf.ty bufTU_global_inibuf.init?)) = 1 := by
  simp only [alignofTy, alignofAux, resolveDeclTy, bufTU_global_inibuf, IntKind.align, IntKind.bytes, IntKind.bits]
  rfl

/-- The initialized blocks for errno, version, its string, mem_default, and inibuf are allocated in order. -/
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

private def initMem (e g0 g1 g2 s : UInt64) (he : e.toNat % 4 = 0)
    (hg0 : g0.toNat % 8 = 0) (hg1 : g1.toNat % 8 = 0) : Mem :=
  markRo (inibufRawMem (memDefaultMem e g0 g1 s he hg0 hg1) g2) 4

private abbrev versionEnv : Env := [("version", 1, versionTy), ("errno", 0, .int .i32)]
private abbrev memEnv : Env := [("mem_default", 3, memTy), ("version", 1, versionTy), ("errno", 0, .int .i32)]
private abbrev initEnv : Env := [("inibuf", 4, inibufTy), ("mem_default", 3, memTy), ("version", 1, versionTy), ("errno", 0, .int .i32)]

private abbrev linked : Prog := { baseProg with
  globalEnv := initEnv
  fnStatics := fun k => ([
    ("nghttp3_opl_clear", ([] : Env)), ("nghttp3_opl_pop", []),
    ("nghttp3_opl_push", []), ("nghttp3_opl_init", []),
    ("nghttp3_range_not_after", []), ("nghttp3_range_cut", []),
    ("nghttp3_range_eq", []), ("nghttp3_range_len", []),
    ("nghttp3_range_intersect", []), ("nghttp3_range_init", []),
    ("nghttp3_typed_buf_shared_init", []), ("nghttp3_typed_buf_init", []),
    ("nghttp3_buf_swap", []), ("nghttp3_buf_reserve", []), ("nghttp3_buf_reset", []),
    ("nghttp3_buf_offset", []), ("nghttp3_buf_cap", []), ("nghttp3_buf_len", []),
    ("nghttp3_buf_left", []), ("nghttp3_buf_free", []), ("nghttp3_buf_wrap_init", []),
    ("nghttp3_buf_init", []),
    ("nghttp3_mem_realloc", []), ("nghttp3_mem_calloc", []),
    ("nghttp3_mem_free", []), ("nghttp3_mem_malloc", []), ("nghttp3_mem_default", []),
    ("default_realloc", []), ("default_calloc", []), ("default_free", []), ("default_malloc", []),
    ("nghttp3_vec_len_uvarint", []), ("nghttp3_vec_len", []),
    ("nghttp3_err_is_fatal", []), ("nghttp3_err_infer_quic_app_error_code", []),
    ("nghttp3_strerror", []), ("nghttp3_set_debug_vprintf_callback", []), ("nghttp3_version", [])
  ].lookup k).getD [] }

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

private theorem init_eq (gb sb str : Nat → UInt64) (eb : UInt64) :
    initProg Nghttp3.allFiles gb sb str eb =
      if he : eb.toNat % 4 = 0 then
        if hg0 : (gb 0).toNat % 8 = 0 then
          if hg1 : (gb 1).toNat % 8 = 0 then some
            (linked, initEnv, initMem eb (gb 0) (gb 1) (gb 2) (str 0) he hg0 hg1, {errnoBlk := 0})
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
        pure ((bufTU_global_inibuf.name, b3, ty3) :: (memTU_global_mem_default.name, b2, ty2) :: (versionTU_global_version.name, b, ty) :: [("errno", 0, .int .i32)], m3, ns3))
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
        rw [writeInitVal.eq_5 _ _ _ _ _ _ versionTy _ _ "nghttp3_info" rfl,
          show baseProg.tags.lookup "nghttp3_info" = some (.structDef fields) from rfl]
        simp only [writeInitFields, writeInitVal.eq_def, CTy.unqual, evalConstExpr.eq_2,
          CTy.stripConst, alignofTy, alignofAux, sizeofTy, sizeofAux, alignUp, IntKind.align,
          IntKind.bytes, IntKind.bits, bind, Option.bind, Option.map]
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
        have henum : ∀ x, enumConst? baseProg.tags x = none := by
          intro x
          rw [show baseProg.tags = [("nghttp3_info", .structDef fields), ("nghttp3_mem", .structDef memFields), ("nghttp3_vec", .structDef vecFields), ("nghttp3_buf", .structDef bufFields), ("nghttp3_range", .structDef rangeFields), ("nghttp3_opl_entry", .structDef oplEntryFields), ("nghttp3_opl", .structDef oplFields)] from rfl]
          simp only [enumConst?]
        have he0 : evalConstExpr baseProg versionEnv mm0 str 1
            (.paren (.cast (.ptr .void) (.lit 0))) =
            some (.null, .ptr .void, mm0, 1) := by
          unfold evalConstExpr; rfl
        have he1 : evalConstExpr baseProg versionEnv mm1 str 1 (.var "default_malloc") =
            some (.fnPtr "default_malloc", .fnPtr (.ptr .void) [sizeTy, .ptr .void] false, mm1, 1) := by
          unfold evalConstExpr; dsimp only [versionEnv, List.lookup]; rw [henum]; rfl
        have he2 : evalConstExpr baseProg versionEnv mm2 str 1 (.var "default_free") =
            some (.fnPtr "default_free", .fnPtr .void [.ptr .void, .ptr .void] false, mm2, 1) := by
          unfold evalConstExpr; dsimp only [versionEnv, List.lookup]; rw [henum]; rfl
        have he3 : evalConstExpr baseProg versionEnv mm3 str 1 (.var "default_calloc") =
            some (.fnPtr "default_calloc", .fnPtr (.ptr .void) [sizeTy, sizeTy, .ptr .void] false, mm3, 1) := by
          unfold evalConstExpr; dsimp only [versionEnv, List.lookup]; rw [henum]; rfl
        have he4 : evalConstExpr baseProg versionEnv mm4 str 1 (.var "default_realloc") =
            some (.fnPtr "default_realloc", .fnPtr (.ptr .void) [.ptr .void, sizeTy, .ptr .void] false, mm4, 1) := by
          unfold evalConstExpr; dsimp only [versionEnv, List.lookup]; rw [henum]; rfl
        have hwriteMem : writeInitVal baseProg versionEnv mm0 str 3 0 memTy
            memDefaultInit 1 = some (memDefaultMem eb (gb 0) (gb 1) (str 0) he hg0 hg1, 1) := by
          change writeInitVal _ _ _ _ _ _ _ (.list _) _ = _
          rw [writeInitVal.eq_5 _ _ _ _ _ _ memTy _ _ "nghttp3_mem" rfl,
            show baseProg.tags.lookup "nghttp3_mem" = some (.structDef memFields) from rfl]
          simp only [writeInitFields, writeInitVal.eq_def, CTy.stripConst,
            alignofTy, alignofAux, sizeofTy, sizeofAux, alignUp, bind, Option.bind, Option.map]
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
            some (4, inibufTy, initMem eb (gb 0) (gb 1) (gb 2) (str 0) he hg0 hg1, 1) := by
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
          rw (config := {transparency := .all}) [hinibuf]
          dsimp only [bind, Option.bind, pure, Pure.pure, bufTU_global_inibuf]
        have hstat : collectFnStatics versionTU_fn_nghttp3_version.body = [] := by
          simp [versionTU_fn_nghttp3_version, collectFnStatics]
        change (initProg.initStatics sb str baseProg initEnv 0 1 _ []
          [versionTU_fn_nghttp3_version, debugTU_fn_nghttp3_set_debug_vprintf_callback,
           errTU_fn_nghttp3_strerror, errTU_fn_nghttp3_err_infer_quic_app_error_code,
           errTU_fn_nghttp3_err_is_fatal, vecTU_fn_nghttp3_vec_len,
           vecTU_fn_nghttp3_vec_len_uvarint, memTU_fn_default_malloc, memTU_fn_default_free,
           memTU_fn_default_calloc, memTU_fn_default_realloc, memTU_fn_nghttp3_mem_default,
           memTU_fn_nghttp3_mem_malloc, memTU_fn_nghttp3_mem_free, memTU_fn_nghttp3_mem_calloc,
           memTU_fn_nghttp3_mem_realloc,
           bufTU_fn_nghttp3_buf_init, bufTU_fn_nghttp3_buf_wrap_init, bufTU_fn_nghttp3_buf_free,
           bufTU_fn_nghttp3_buf_left, bufTU_fn_nghttp3_buf_len, bufTU_fn_nghttp3_buf_cap,
           bufTU_fn_nghttp3_buf_offset, bufTU_fn_nghttp3_buf_reset, bufTU_fn_nghttp3_buf_reserve,
           bufTU_fn_nghttp3_buf_swap, bufTU_fn_nghttp3_typed_buf_init,
           bufTU_fn_nghttp3_typed_buf_shared_init,
           rangeTU_fn_nghttp3_range_init, rangeTU_fn_nghttp3_range_intersect,
           rangeTU_fn_nghttp3_range_len, rangeTU_fn_nghttp3_range_eq,
           rangeTU_fn_nghttp3_range_cut, rangeTU_fn_nghttp3_range_not_after,
           oplTU_fn_nghttp3_opl_init, oplTU_fn_nghttp3_opl_push,
           oplTU_fn_nghttp3_opl_pop, oplTU_fn_nghttp3_opl_clear] >>= _) = _
        have hd : collectFnStatics debugTU_fn_nghttp3_set_debug_vprintf_callback.body = [] := by
          simp [debugTU_fn_nghttp3_set_debug_vprintf_callback, collectFnStatics]
        have hs0 : collectFnStatics errTU_fn_nghttp3_strerror.body = [] := by
          simp [errTU_fn_nghttp3_strerror, collectFnStatics]
        have hs1 : collectFnStatics errTU_fn_nghttp3_err_infer_quic_app_error_code.body = [] := by
          simp [errTU_fn_nghttp3_err_infer_quic_app_error_code, collectFnStatics]
        have hs2 : collectFnStatics errTU_fn_nghttp3_err_is_fatal.body = [] := by
          simp [errTU_fn_nghttp3_err_is_fatal, collectFnStatics]
        have hv0 : collectFnStatics vecTU_fn_nghttp3_vec_len.body = [] := by
          simp [vecTU_fn_nghttp3_vec_len, collectFnStatics]
        have hv1 : collectFnStatics vecTU_fn_nghttp3_vec_len_uvarint.body = [] := by
          simp [vecTU_fn_nghttp3_vec_len_uvarint, collectFnStatics]
        have hm0 : collectFnStatics memTU_fn_default_malloc.body = [] := by
          simp [memTU_fn_default_malloc, collectFnStatics]
        have hm1 : collectFnStatics memTU_fn_default_free.body = [] := by
          simp [memTU_fn_default_free, collectFnStatics]
        have hm2 : collectFnStatics memTU_fn_default_calloc.body = [] := by
          simp [memTU_fn_default_calloc, collectFnStatics]
        have hm3 : collectFnStatics memTU_fn_default_realloc.body = [] := by
          simp [memTU_fn_default_realloc, collectFnStatics]
        have hm4 : collectFnStatics memTU_fn_nghttp3_mem_default.body = [] := by
          simp [memTU_fn_nghttp3_mem_default, collectFnStatics]
        have hm5 : collectFnStatics memTU_fn_nghttp3_mem_malloc.body = [] := by
          simp [memTU_fn_nghttp3_mem_malloc, collectFnStatics]
        have hm6 : collectFnStatics memTU_fn_nghttp3_mem_free.body = [] := by
          simp [memTU_fn_nghttp3_mem_free, collectFnStatics]
        have hm7 : collectFnStatics memTU_fn_nghttp3_mem_calloc.body = [] := by
          simp [memTU_fn_nghttp3_mem_calloc, collectFnStatics]
        have hm8 : collectFnStatics memTU_fn_nghttp3_mem_realloc.body = [] := by
          simp [memTU_fn_nghttp3_mem_realloc, collectFnStatics]
        have hb0 : collectFnStatics bufTU_fn_nghttp3_buf_init.body = [] := by
          simp [bufTU_fn_nghttp3_buf_init, collectFnStatics]
        have hb1 : collectFnStatics bufTU_fn_nghttp3_buf_wrap_init.body = [] := by
          simp [bufTU_fn_nghttp3_buf_wrap_init, collectFnStatics]
        have hb2 : collectFnStatics bufTU_fn_nghttp3_buf_free.body = [] := by
          simp [bufTU_fn_nghttp3_buf_free, collectFnStatics]
        have hb3 : collectFnStatics bufTU_fn_nghttp3_buf_left.body = [] := by
          simp [bufTU_fn_nghttp3_buf_left, collectFnStatics]
        have hb4 : collectFnStatics bufTU_fn_nghttp3_buf_len.body = [] := by
          simp [bufTU_fn_nghttp3_buf_len, collectFnStatics]
        have hb5 : collectFnStatics bufTU_fn_nghttp3_buf_cap.body = [] := by
          simp [bufTU_fn_nghttp3_buf_cap, collectFnStatics]
        have hb6 : collectFnStatics bufTU_fn_nghttp3_buf_offset.body = [] := by
          simp [bufTU_fn_nghttp3_buf_offset, collectFnStatics]
        have hb7 : collectFnStatics bufTU_fn_nghttp3_buf_reset.body = [] := by
          simp [bufTU_fn_nghttp3_buf_reset, collectFnStatics]
        have hb8 : collectFnStatics bufTU_fn_nghttp3_buf_reserve.body = [] := by
          simp [bufTU_fn_nghttp3_buf_reserve, collectFnStatics]
        have hb9 : collectFnStatics bufTU_fn_nghttp3_buf_swap.body = [] := by
          simp [bufTU_fn_nghttp3_buf_swap, collectFnStatics]
        have hb10 : collectFnStatics bufTU_fn_nghttp3_typed_buf_init.body = [] := by
          simp [bufTU_fn_nghttp3_typed_buf_init, collectFnStatics]
        have hb11 : collectFnStatics bufTU_fn_nghttp3_typed_buf_shared_init.body = [] := by
          simp [bufTU_fn_nghttp3_typed_buf_shared_init, collectFnStatics]
        have hr0 : collectFnStatics rangeTU_fn_nghttp3_range_init.body = [] := by
          simp [rangeTU_fn_nghttp3_range_init, collectFnStatics]
        have hr1 : collectFnStatics rangeTU_fn_nghttp3_range_intersect.body = [] := by
          simp [rangeTU_fn_nghttp3_range_intersect, collectFnStatics]
        have hr2 : collectFnStatics rangeTU_fn_nghttp3_range_len.body = [] := by
          simp [rangeTU_fn_nghttp3_range_len, collectFnStatics]
        have hr3 : collectFnStatics rangeTU_fn_nghttp3_range_eq.body = [] := by
          simp [rangeTU_fn_nghttp3_range_eq, collectFnStatics]
        have hr4 : collectFnStatics rangeTU_fn_nghttp3_range_cut.body = [] := by
          simp [rangeTU_fn_nghttp3_range_cut, collectFnStatics]
        have hr5 : collectFnStatics rangeTU_fn_nghttp3_range_not_after.body = [] := by
          simp [rangeTU_fn_nghttp3_range_not_after, collectFnStatics]
        have ho0 : collectFnStatics oplTU_fn_nghttp3_opl_init.body = [] := by
          simp [oplTU_fn_nghttp3_opl_init, collectFnStatics]
        have ho1 : collectFnStatics oplTU_fn_nghttp3_opl_push.body = [] := by
          simp [oplTU_fn_nghttp3_opl_push, collectFnStatics]
        have ho2 : collectFnStatics oplTU_fn_nghttp3_opl_pop.body = [] := by
          simp [oplTU_fn_nghttp3_opl_pop, collectFnStatics]
        have ho3 : collectFnStatics oplTU_fn_nghttp3_opl_clear.body = [] := by
          simp [oplTU_fn_nghttp3_opl_clear, collectFnStatics]
        simp only [initProg.initStatics, hstat, hd, hs0, hs1, hs2, hv0, hv1,
          hm0, hm1, hm2, hm3, hm4, hm5, hm6, hm7, hm8,
          hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8, hb9, hb10, hb11,
          hr0, hr1, hr2, hr3, hr4, hr5, ho0, ho1, ho2, ho3,
          List.foldlM_nil, bind, Option.bind, pure, Pure.pure]
        rfl
      · rfl
    · rfl
  · rfl


theorem init_exists : ∃ gb sb str eb, (initProg Nghttp3.allFiles gb sb str eb).isSome := by
  refine ⟨fun _ => 4096, fun _ => 8192, fun _ => 12288, 16384, ?_⟩
  rw [init_eq]
  rfl

/-- Linkage and the readable version fields in a client memory retaining both library blocks. -/
theorem init_facts {gb sb str eb prog env m0 os0}
    (hi : initProg Nghttp3.allFiles gb sb str eb = some (prog, env, m0, os0)) :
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
  let m0 := initMem eb (gb 0) (gb 1) (gb 2) (str 0) he hg0 hg1
  have hb : m.blocks 1 = m0.blocks 1 := kept 1 _ (by rfl) (by decide) rfl
  have hs : m.blocks 2 = m0.blocks 2 := kept 2 _ (by rfl) (by decide) rfl
  let intAlign := max 1 (alignofTy linked.tags (.int .i32))
  let intSize := sizeofTy linked.tags (.int .i32)
  let ptrAlign := max 1 (alignofTy linked.tags (.ptr (.const_ (.int .i8))))
  let ageOff := alignUp 0 intAlign
  let numOff := alignUp (ageOff + intSize) intAlign
  let strOff := alignUp (numOff + intSize) ptrAlign
  have layoutAge : fieldLayout? linked.tags (.structTy "nghttp3_info") "age" = some (0, .int .i32) := by
    change some (ageOff, CTy.int .i32) = _
    dsimp only [ageOff, intAlign]
    simp only [alignofTy, alignofAux]
    rfl
  have layoutNum : fieldLayout? linked.tags (.structTy "nghttp3_info") "version_num" = some (4, .int .i32) := by
    change some (numOff, CTy.int .i32) = _
    dsimp only [numOff, ageOff, intSize, intAlign]
    simp only [alignofTy, alignofAux, sizeofTy, sizeofAux]
    rfl
  have layoutStr : fieldLayout? linked.tags (.structTy "nghttp3_info") "version_str" = some (8, .ptr (.const_ (.int .i8))) := by
    change some (strOff, CTy.ptr (.const_ (.int .i8))) = _
    dsimp only [strOff, numOff, ageOff, intSize, intAlign, ptrAlign]
    simp only [alignofTy, alignofAux, sizeofTy, sizeofAux]
    rfl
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
    (hi : initProg Nghttp3.allFiles gb sb str eb = some (prog, env, m0, os0)) :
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
    (hi : initProg Nghttp3.allFiles gb sb str eb = some (prog, env, m0, os0)) :
    prog.fns = (progOfTUs Nghttp3.allFiles).fns ∧
    prog.fnProtos = (progOfTUs Nghttp3.allFiles).fnProtos := by
  rw [init_eq] at hi
  split at hi <;> try contradiction
  split at hi <;> try contradiction
  split at hi <;> try contradiction
  cases hi
  exact ⟨rfl, rfl⟩

theorem vec_link {gb sb str eb prog env m0 os0}
    (hi : initProg Nghttp3.allFiles gb sb str eb = some (prog, env, m0, os0)) :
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
      show linked.tags.length = 7 from rfl,
      show linked.tags.lookup "nghttp3_vec" = some (.structDef vecFields) from rfl,
      alignUp, IntKind.bytes, IntKind.align, IntKind.bits]
    rfl
  · let ptrAlign := max 1 (alignofTy linked.tags (.ptr (.typedef "uint8_t" (.int .u8))))
    let ptrSize := sizeofTy linked.tags (.ptr (.typedef "uint8_t" (.int .u8)))
    let sizeAlign := max 1 (alignofTy linked.tags (.typedef "size_t" (.int .u64)))
    let baseOff := alignUp 0 ptrAlign
    let lenOff := alignUp (baseOff + ptrSize) sizeAlign
    change some (lenOff, CTy.typedef "size_t" (.int .u64)) = _
    dsimp only [lenOff, baseOff, ptrSize, ptrAlign, sizeAlign]
    simp only [alignofTy, alignofAux, sizeofTy, sizeofAux, IntKind.align, IntKind.bytes, IntKind.bits]
    rfl

theorem mem_init_facts {gb sb str eb prog env m0 os0}
    (hi : initProg Nghttp3.allFiles gb sb str eb = some (prog, env, m0, os0)) :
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
  let m0 := initMem eb (gb 0) (gb 1) (gb 2) (str 0) he hg0 hg1
  have hb : m.blocks 3 = m0.blocks 3 := kept 3 _ (by rfl) (by decide) rfl
  let ptrAlign := max 1 (alignofTy linked.tags (.ptr .void))
  let ptrSize := sizeofTy linked.tags (.ptr .void)
  let mAlign := max 1 (alignofTy linked.tags (.typedef "nghttp3_malloc" (.fnPtr (.ptr .void) [sizeTy, .ptr .void] false)))
  let mSize := sizeofTy linked.tags (.typedef "nghttp3_malloc" (.fnPtr (.ptr .void) [sizeTy, .ptr .void] false))
  let fAlign := max 1 (alignofTy linked.tags (.typedef "nghttp3_free" (.fnPtr .void [.ptr .void, .ptr .void] false)))
  let fSize := sizeofTy linked.tags (.typedef "nghttp3_free" (.fnPtr .void [.ptr .void, .ptr .void] false))
  let cAlign := max 1 (alignofTy linked.tags (.typedef "nghttp3_calloc" (.fnPtr (.ptr .void) [sizeTy, sizeTy, .ptr .void] false)))
  let cSize := sizeofTy linked.tags (.typedef "nghttp3_calloc" (.fnPtr (.ptr .void) [sizeTy, sizeTy, .ptr .void] false))
  let rAlign := max 1 (alignofTy linked.tags (.typedef "nghttp3_realloc" (.fnPtr (.ptr .void) [.ptr .void, sizeTy, .ptr .void] false)))
  let off0 := alignUp 0 ptrAlign
  let off1 := alignUp (off0 + ptrSize) mAlign
  let off2 := alignUp (off1 + mSize) fAlign
  let off3 := alignUp (off2 + fSize) cAlign
  let off4 := alignUp (off3 + cSize) rAlign
  have l0 : fieldLayout? linked.tags (.structTy "nghttp3_mem") "user_data" = some (0, .ptr .void) := by
    change some (off0, CTy.ptr .void) = _
    dsimp only [off0, ptrAlign]
    simp only [alignofTy, alignofAux]
    rfl
  have l1 : fieldLayout? linked.tags (.structTy "nghttp3_mem") "malloc" =
      some (8, .typedef "nghttp3_malloc" (.fnPtr (.ptr .void) [sizeTy, .ptr .void] false)) := by
    change some (off1, _) = _
    dsimp only [off1, off0, ptrSize, ptrAlign, mAlign]
    simp only [alignofTy, alignofAux, sizeofTy, sizeofAux]
    rfl
  have l2 : fieldLayout? linked.tags (.structTy "nghttp3_mem") "free" =
      some (16, .typedef "nghttp3_free" (.fnPtr .void [.ptr .void, .ptr .void] false)) := by
    change some (off2, _) = _
    dsimp only [off2, off1, off0, ptrSize, ptrAlign, mSize, mAlign, fAlign]
    simp only [alignofTy, alignofAux, sizeofTy, sizeofAux]
    rfl
  have l3 : fieldLayout? linked.tags (.structTy "nghttp3_mem") "calloc" =
      some (24, .typedef "nghttp3_calloc" (.fnPtr (.ptr .void) [sizeTy, sizeTy, .ptr .void] false)) := by
    change some (off3, _) = _
    dsimp only [off3, off2, off1, off0, ptrSize, ptrAlign, mSize, mAlign, fSize, fAlign, cAlign]
    simp only [alignofTy, alignofAux, sizeofTy, sizeofAux]
    rfl
  have l4 : fieldLayout? linked.tags (.structTy "nghttp3_mem") "realloc" =
      some (32, .typedef "nghttp3_realloc" (.fnPtr (.ptr .void) [.ptr .void, sizeTy, .ptr .void] false)) := by
    change some (off4, _) = _
    dsimp only [off4, off3, off2, off1, off0, ptrSize, ptrAlign, mSize, mAlign, fSize, fAlign, cSize, cAlign, rAlign]
    simp only [alignofTy, alignofAux, sizeofTy, sizeofAux]
    rfl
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
    (hi : initProg Nghttp3.allFiles gb sb str eb = some (prog, env, m0, os0)) :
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
     (∀ x, enumConst? prog.tags x = none)) ∧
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
  · intro x
    rw [show linked.tags = [("nghttp3_info", .structDef fields), ("nghttp3_mem", .structDef memFields), ("nghttp3_vec", .structDef vecFields), ("nghttp3_buf", .structDef bufFields), ("nghttp3_range", .structDef rangeFields), ("nghttp3_opl_entry", .structDef oplEntryFields), ("nghttp3_opl", .structDef oplFields)] from rfl]
    simp only [enumConst?]
  · simp only [sizeofTy, sizeofAux, sizeofStructFields, alignofAux,
      show linked.tags.length = 7 from rfl,
      show linked.tags.lookup "nghttp3_buf" = some (.structDef bufFields) from rfl,
      alignUp]
    rfl
  · simp only [alignofTy, alignofAux, alignofFields,
      show linked.tags.length = 7 from rfl,
      show linked.tags.lookup "nghttp3_buf" = some (.structDef bufFields) from rfl]
    rfl
  · simp only [sizeofTy, sizeofAux, IntKind.bytes, IntKind.bits]
  · let pa := max 1 (alignofTy linked.tags (.ptr u8Ty))
    let o0 := alignUp 0 pa
    change some (o0, CTy.ptr u8Ty) = _
    dsimp only [o0, pa]; simp only [alignofTy, alignofAux]; rfl
  · let pa := max 1 (alignofTy linked.tags (.ptr u8Ty))
    let ps := sizeofTy linked.tags (.ptr u8Ty)
    let o0 := alignUp 0 pa
    let o1 := alignUp (o0 + ps) pa
    change some (o1, CTy.ptr u8Ty) = _
    dsimp only [o1, o0, ps, pa]; simp only [alignofTy, alignofAux, sizeofTy, sizeofAux]; rfl
  · let pa := max 1 (alignofTy linked.tags (.ptr u8Ty))
    let ps := sizeofTy linked.tags (.ptr u8Ty)
    let o0 := alignUp 0 pa
    let o1 := alignUp (o0 + ps) pa
    let o2 := alignUp (o1 + ps) pa
    change some (o2, CTy.ptr u8Ty) = _
    dsimp only [o2, o1, o0, ps, pa]; simp only [alignofTy, alignofAux, sizeofTy, sizeofAux]; rfl
  · let pa := max 1 (alignofTy linked.tags (.ptr u8Ty))
    let ps := sizeofTy linked.tags (.ptr u8Ty)
    let o0 := alignUp 0 pa
    let o1 := alignUp (o0 + ps) pa
    let o2 := alignUp (o1 + ps) pa
    let o3 := alignUp (o2 + ps) pa
    change some (o3, CTy.ptr u8Ty) = _
    dsimp only [o3, o2, o1, o0, ps, pa]; simp only [alignofTy, alignofAux, sizeofTy, sizeofAux]; rfl
  · let pa := max 1 (alignofTy linked.tags (.ptr .void))
    let o0 := alignUp 0 pa
    change some (o0, CTy.ptr .void) = _
    dsimp only [o0, pa]; simp only [alignofTy, alignofAux]; rfl
  · let pa := max 1 (alignofTy linked.tags (.ptr .void))
    let ps := sizeofTy linked.tags (.ptr .void)
    let ma := max 1 (alignofTy linked.tags (.typedef "nghttp3_malloc" (.fnPtr (.ptr .void) [sizeTy, .ptr .void] false)))
    let ms := sizeofTy linked.tags (.typedef "nghttp3_malloc" (.fnPtr (.ptr .void) [sizeTy, .ptr .void] false))
    let fa := max 1 (alignofTy linked.tags (.typedef "nghttp3_free" (.fnPtr .void [.ptr .void, .ptr .void] false)))
    let o0 := alignUp 0 pa
    let o1 := alignUp (o0 + ps) ma
    let o2 := alignUp (o1 + ms) fa
    change some (o2, _) = _
    dsimp only [o2, o1, o0, ps, pa, ms, ma, fa]; simp only [alignofTy, alignofAux, sizeofTy, sizeofAux]; rfl
  · intro m kept
    let m0 := initMem eb (gb 0) (gb 1) (gb 2) (str 0) he hg0 hg1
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
    | 1 => simp [initMem, markRo, memDefaultMem, versionMem] at hb0; cases hb0; cases hsz
    | 2 => simp [initMem, markRo, memDefaultMem, versionMem] at hb0; cases hb0; cases hsz
    | 3 => simp [initMem, markRo, memDefaultMem, versionMem] at hb0; cases hb0; cases hsz
    | 4 => exact hp
    | n + 5 =>
      have hnb : (initMem eb (gb 0) (gb 1) (gb 2) (str 0) he hg0 hg1).nextBlock = 5 := rfl
      have hfresh := (initMem eb (gb 0) (gb 1) (gb 2) (str 0) he hg0 hg1).fresh (n + 5) (by rw [hnb]; exact Nat.le_add_left 5 n)
      rw [hfresh] at hb0
      cases hb0

theorem mem_fn_layouts {gb sb str eb prog env m0 os0}
    (hi : initProg Nghttp3.allFiles gb sb str eb = some (prog, env, m0, os0)) :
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
  let ptrAlign := max 1 (alignofTy linked.tags (.ptr .void))
  let ptrSize := sizeofTy linked.tags (.ptr .void)
  let mAlign := max 1 (alignofTy linked.tags (.typedef "nghttp3_malloc" (.fnPtr (.ptr .void) [sizeTy, .ptr .void] false)))
  let mSize := sizeofTy linked.tags (.typedef "nghttp3_malloc" (.fnPtr (.ptr .void) [sizeTy, .ptr .void] false))
  let fAlign := max 1 (alignofTy linked.tags (.typedef "nghttp3_free" (.fnPtr .void [.ptr .void, .ptr .void] false)))
  let fSize := sizeofTy linked.tags (.typedef "nghttp3_free" (.fnPtr .void [.ptr .void, .ptr .void] false))
  let cAlign := max 1 (alignofTy linked.tags (.typedef "nghttp3_calloc" (.fnPtr (.ptr .void) [sizeTy, sizeTy, .ptr .void] false)))
  let cSize := sizeofTy linked.tags (.typedef "nghttp3_calloc" (.fnPtr (.ptr .void) [sizeTy, sizeTy, .ptr .void] false))
  let rAlign := max 1 (alignofTy linked.tags (.typedef "nghttp3_realloc" (.fnPtr (.ptr .void) [.ptr .void, sizeTy, .ptr .void] false)))
  let off0 := alignUp 0 ptrAlign
  let off1 := alignUp (off0 + ptrSize) mAlign
  let off2 := alignUp (off1 + mSize) fAlign
  let off3 := alignUp (off2 + fSize) cAlign
  let off4 := alignUp (off3 + cSize) rAlign
  refine ⟨⟨8, .typedef "nghttp3_malloc" (.fnPtr (.ptr .void) [sizeTy, .ptr .void] false), ?_, _, _, _, rfl⟩,
    ⟨24, .typedef "nghttp3_calloc" (.fnPtr (.ptr .void) [sizeTy, sizeTy, .ptr .void] false), ?_, _, _, _, rfl⟩,
    ⟨32, .typedef "nghttp3_realloc" (.fnPtr (.ptr .void) [.ptr .void, sizeTy, .ptr .void] false), ?_, _, _, _, rfl⟩, ?_⟩
  · change some (off1, _) = _
    dsimp only [off1, off0, ptrSize, ptrAlign, mAlign]
    simp only [alignofTy, alignofAux, sizeofTy, sizeofAux]; rfl
  · change some (off3, _) = _
    dsimp only [off3, off2, off1, off0, ptrSize, ptrAlign, mSize, mAlign, fSize, fAlign, cAlign]
    simp only [alignofTy, alignofAux, sizeofTy, sizeofAux]; rfl
  · change some (off4, _) = _
    dsimp only [off4, off3, off2, off1, off0, ptrSize, ptrAlign, mSize, mAlign, fSize, fAlign, cSize, cAlign, rAlign]
    simp only [alignofTy, alignofAux, sizeofTy, sizeofAux]; rfl
  · exact ⟨{ size := 1, align := 1, perm := .ro, kind := .global, baseAddr := gb 2, bytes := fun _ => .byte 0, sizeLt := by decide, alignPos := by decide, baseAligned := Nat.mod_one _ }, rfl, by decide, rfl⟩

theorem range_link {gb sb str eb prog env m0 os0}
    (hi : initProg Nghttp3.allFiles gb sb str eb = some (prog, env, m0, os0)) :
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
      show linked.tags.length = 7 from rfl,
      show linked.tags.lookup "nghttp3_range" = some (.structDef rangeFields) from rfl,
      alignUp, IntKind.bytes, IntKind.align, IntKind.bits]
    rfl
  · simp only [alignofTy, alignofAux, alignofFields,
      show linked.tags.length = 7 from rfl,
      show linked.tags.lookup "nghttp3_range" = some (.structDef rangeFields) from rfl,
      IntKind.align, IntKind.bytes, IntKind.bits]
    rfl
  · let u64Align := max 1 (alignofTy linked.tags u64Ty)
    let o0 := alignUp 0 u64Align
    change some (o0, u64Ty) = _
    dsimp only [o0, u64Align]
    simp only [alignofTy, alignofAux, IntKind.align, IntKind.bytes, IntKind.bits]
    rfl
  · let u64Align := max 1 (alignofTy linked.tags u64Ty)
    let u64Size := sizeofTy linked.tags u64Ty
    let o0 := alignUp 0 u64Align
    let o1 := alignUp (o0 + u64Size) u64Align
    change some (o1, u64Ty) = _
    dsimp only [o1, o0, u64Size, u64Align]
    simp only [alignofTy, alignofAux, sizeofTy, sizeofAux, IntKind.align, IntKind.bytes, IntKind.bits]
    rfl

theorem opl_link {gb sb str eb prog env m0 os0}
    (hi : initProg Nghttp3.allFiles gb sb str eb = some (prog, env, m0, os0)) :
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
      show linked.tags.length = 7 from rfl,
      show linked.tags.lookup "nghttp3_opl" = some (.structDef oplFields) from rfl,
      alignUp]
    rfl
  · simp only [alignofTy, alignofAux, alignofFields,
      show linked.tags.length = 7 from rfl,
      show linked.tags.lookup "nghttp3_opl" = some (.structDef oplFields) from rfl]
    rfl
  · let pa := max 1 (alignofTy linked.tags (.ptr oplEntryTy))
    let o0 := alignUp 0 pa
    change some (o0, CTy.ptr oplEntryTy) = _
    dsimp only [o0, pa]
    simp only [alignofTy, alignofAux]
    rfl
  · simp only [sizeofTy, sizeofAux, sizeofStructFields, alignofAux,
      show linked.tags.length = 7 from rfl,
      show linked.tags.lookup "nghttp3_opl_entry" = some (.structDef oplEntryFields) from rfl,
      alignUp]
    rfl
  · simp only [alignofTy, alignofAux, alignofFields,
      show linked.tags.length = 7 from rfl,
      show linked.tags.lookup "nghttp3_opl_entry" = some (.structDef oplEntryFields) from rfl]
    rfl
  · let pa := max 1 (alignofTy linked.tags (.ptr oplEntryTy))
    let o0 := alignUp 0 pa
    change some (o0, CTy.ptr oplEntryTy) = _
    dsimp only [o0, pa]
    simp only [alignofTy, alignofAux]
    rfl

end Nghttp3.Proof

import Nghttp3.Safety
import VCGen.Call

namespace Nghttp3.Proof

open Nghttp3.Err Nghttp3.Debug Nghttp3.Vec C99 Machine C99.Sem C99.Spec Nghttp3.Spec Nghttp3.Version

abbrev versionTy := CTy.typedef "nghttp3_info" (.structTy "nghttp3_info")
private abbrev baseProg := progOfTUs Nghttp3.allFiles

private abbrev versionInit := versionTU_global_version.init?.get (by rfl)
private abbrev fields : List (String × CTy) :=
  [("age", .int .i32), ("version_num", .int .i32), ("version_str", .ptr (.const_ (.int .i8)))]
private abbrev vecFields : List (String × CTy) :=
  [("base", .ptr (.typedef "uint8_t" (.int .u8))), ("len", .typedef "size_t" (.int .u64))]

private theorem object_size : max 1 (sizeofTy baseProg.tags (resolveDeclTy versionTU_global_version.ty versionTU_global_version.init?)) = 16 := by
  simp only [sizeofTy, sizeofAux, sizeofStructFields, alignofAux,
    resolveDeclTy, versionTU_global_version,
    show baseProg.tags.length = 2 from rfl,
    show baseProg.tags.lookup "nghttp3_info" = some (.structDef fields) from rfl,
    alignUp, IntKind.bytes, IntKind.align, IntKind.bits]
  rfl

private theorem object_align : max 1 (alignofTy baseProg.tags (resolveDeclTy versionTU_global_version.ty versionTU_global_version.init?)) = 8 := by
  simp only [alignofTy, alignofAux, alignofFields, resolveDeclTy, versionTU_global_version,
    show baseProg.tags.length = 2 from rfl,
    show baseProg.tags.lookup "nghttp3_info" = some (.structDef fields) from rfl,
    IntKind.align, IntKind.bytes, IntKind.bits]
  rfl

/-- The initialized blocks for errno, the version object, and the literal are allocated in order. -/
private abbrev errnoMem (e : UInt64) (he : e.toNat % 4 = 0) :=
  (Mem.empty.alloc 4 4 .rw .global e (fun _ => .byte 0) (by decide) (by decide) he).2
private abbrev objectMem (m : Mem) (g : UInt64) (hg : g.toNat % 8 = 0) :=
  (m.alloc 16 8 .rw .global g (fun _ => .byte 0) (by decide) (by decide) hg).2
private abbrev stringMem (m : Mem) (s : UInt64) :=
  (m.alloc 8 1 .ro .global s (fun i => .byte (("1.19.90".toUTF8[i]?).getD 0))
    (by decide) (by decide) (Nat.mod_one _)).2

private def versionMem (e g s : UInt64) (he : e.toNat % 4 = 0) (hg : g.toNat % 8 = 0) : Mem := Id.run do
  let m := objectMem (errnoMem e he) g hg
  let m := (m.writeBytes 1 0 (Mem.encodeInt .i32 1)).get (by rfl)
  let m := (m.writeBytes 1 4 (Mem.encodeInt .i32 0x01135a)).get (by rfl)
  let m := stringMem m s
  return (m.writeBytes 1 8 (Mem.encodePtr 2 0)).get (by rfl)

private abbrev versionEnv : Env := [("version", 1, versionTy), ("errno", 0, .int .i32)]

private abbrev linked : Prog := { baseProg with
  globalEnv := versionEnv
  fnStatics := fun k => ([
    ("nghttp3_vec_len_uvarint", ([] : Env)), ("nghttp3_vec_len", []),
    ("nghttp3_err_is_fatal", []), ("nghttp3_err_infer_quic_app_error_code", []),
    ("nghttp3_strerror", []), ("nghttp3_set_debug_vprintf_callback", []), ("nghttp3_version", [])
  ].lookup k).getD [] }

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

private theorem init_eq (gb sb str : Nat → UInt64) (eb : UInt64) :
    initProg Nghttp3.allFiles gb sb str eb =
      if he : eb.toNat % 4 = 0 then
        if hg : (gb 0).toNat % 8 = 0 then some
          (linked, versionEnv, versionMem eb (gb 0) (str 0) he hg, {errnoBlk := 0})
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
        pure ([("version", b, ty), ("errno", 0, .int .i32)], m, ns))
      arg 1
      unfold allocVarInit
      dsimp only
      arg 1
      rw [object_size, object_align]
      change (if h : (gb 0).toNat % 8 = 0 then some (1, objectMem (errnoMem eb he) (gb 0) h) else none)
    split
    · rename_i hg
      let m := objectMem (errnoMem eb he) (gb 0) hg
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
      have ptr : writeVal m3 1 8 (.ptr (.const_ (.int .i8))) (.ptr 2 0) = some (versionMem eb (gb 0) (str 0) he hg) := by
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
          versionInit 0 = some (versionMem eb (gb 0) (str 0) he hg, 1) := by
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
        dsimp only [bind, Option.bind, versionTU_global_version]
        dsimp only [resolveDeclTy]
        rw (config := {transparency := .all}) [hwrite]
      have hstat : collectFnStatics versionTU_fn_nghttp3_version.body = [] := by
        simp [versionTU_fn_nghttp3_version, collectFnStatics]
      change (initProg.initStatics sb str baseProg versionEnv 0 1 _ []
        [versionTU_fn_nghttp3_version, debugTU_fn_nghttp3_set_debug_vprintf_callback,
         errTU_fn_nghttp3_strerror, errTU_fn_nghttp3_err_infer_quic_app_error_code,
         errTU_fn_nghttp3_err_is_fatal, vecTU_fn_nghttp3_vec_len,
         vecTU_fn_nghttp3_vec_len_uvarint] >>= _) = _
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
      simp only [initProg.initStatics, hstat, hd, hs0, hs1, hs2, hv0, hv1, List.foldlM_nil, bind, Option.bind, pure, Pure.pure]
      rfl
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
  rename_i hg
  cases hi
  refine ⟨rfl, rfl, rfl, ?_⟩
  intro m kept
  let m0 := versionMem eb (gb 0) (str 0) he hg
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
  cases hi
  exact ⟨rfl, rfl⟩

theorem error_link {gb sb str eb prog env m0 os0}
    (hi : initProg Nghttp3.allFiles gb sb str eb = some (prog, env, m0, os0)) :
    prog.fns = (progOfTUs Nghttp3.allFiles).fns ∧
    prog.fnProtos = (progOfTUs Nghttp3.allFiles).fnProtos := by
  rw [init_eq] at hi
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
  cases hi
  refine ⟨rfl, rfl, ?_, ?_⟩
  · simp only [sizeofTy, sizeofAux, sizeofStructFields, alignofAux,
      show linked.tags.length = 2 from rfl,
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

end Nghttp3.Proof

import Nghttp3.Safety
import VCGen.Call

namespace Nghttp3.Proof

open C99 Machine C99.Sem C99.Spec Nghttp3.Spec Nghttp3.Version

abbrev versionTy := CTy.typedef "nghttp3_info" (.structTy "nghttp3_info")
private abbrev baseProg := progOfTUs Nghttp3.allFiles

private abbrev versionInit := versionTU_global_version.init?.get (by rfl)
private abbrev fields : List (String × CTy) :=
  [("age", .int .i32), ("version_num", .int .i32), ("version_str", .ptr (.const_ (.int .i8)))]

private theorem object_size : max 1 (sizeofTy baseProg.tags (resolveDeclTy versionTU_global_version.ty versionTU_global_version.init?)) = 16 := by
  change max 1 (sizeofTy [("nghttp3_info", TagDef.structDef fields)] (.typedef "nghttp3_info" (.structTy "nghttp3_info"))) = 16
  simp [sizeofTy, sizeofAux, sizeofStructFields, fields, List.lookup, alignUp, IntKind.bytes, IntKind.align, IntKind.bits, memberBit, CTy.bitWidth?]
private theorem object_align : max 1 (alignofTy baseProg.tags (resolveDeclTy versionTU_global_version.ty versionTU_global_version.init?)) = 8 := by
  change max 1 (alignofTy [("nghttp3_info", TagDef.structDef fields)] (.typedef "nghttp3_info" (.structTy "nghttp3_info"))) = 8
  simp [alignofTy, alignofAux, alignofFields, fields, List.lookup, IntKind.align, IntKind.bytes, IntKind.bits]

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
  fnStatics := fun k => ([("nghttp3_version", ([] : Env))].lookup k).getD [] }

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
        dsimp only [bind, Option.bind, versionTU_global_version]
        dsimp only [resolveDeclTy]
        rw (config := {transparency := .all}) [hwrite]
      have hstat : collectFnStatics versionTU_fn_nghttp3_version.body = [] := by
        simp [versionTU_fn_nghttp3_version, collectFnStatics]
      change (initProg.initStatics sb str baseProg versionEnv 0 1 _ [] [versionTU_fn_nghttp3_version] >>= _) = _
      simp only [initProg.initStatics, hstat, List.foldlM_nil, bind, Option.bind, pure, Pure.pure]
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
  have layoutAge : fieldLayout? linked.tags (.structTy "nghttp3_info") "age" = some (0, .int .i32) := by
    change fieldLayout? [("nghttp3_info", TagDef.structDef fields)] (.structTy "nghttp3_info") "age" = _
    simp [fieldLayout?, CTy.unqual, findStructField, fields, List.lookup, memberBit, CTy.bitWidth?, alignofTy, alignUp, IntKind.align, IntKind.bytes, IntKind.bits]
  have layoutNum : fieldLayout? linked.tags (.structTy "nghttp3_info") "version_num" = some (4, .int .i32) := by
    change fieldLayout? [("nghttp3_info", TagDef.structDef fields)] (.structTy "nghttp3_info") "version_num" = _
    simp [fieldLayout?, CTy.unqual, findStructField, fields, List.lookup, memberBit, CTy.bitWidth?, alignofTy, sizeofTy, alignUp, IntKind.align, IntKind.bytes, IntKind.bits]
  have layoutStr : fieldLayout? linked.tags (.structTy "nghttp3_info") "version_str" = some (8, .ptr (.const_ (.int .i8))) := by
    change fieldLayout? [("nghttp3_info", TagDef.structDef fields)] (.structTy "nghttp3_info") "version_str" = _
    simp [fieldLayout?, CTy.unqual, findStructField, fields, List.lookup, memberBit, CTy.bitWidth?, alignofTy, sizeofTy, alignUp, IntKind.align, IntKind.bytes, IntKind.bits]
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

end Nghttp3.Proof

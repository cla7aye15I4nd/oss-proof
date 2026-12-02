import Nghttp2.Safety
import VCGen.Call

set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

namespace Nghttp2.Proof

open C99 Machine C99.Sem C99.Spec Nghttp2.Spec Nghttp2.Version
open Nghttp2.Lib.Debug Nghttp2.Lib.Callbacks Nghttp2.Lib.Option
open Nghttp2.Lib.PrioritySpec Nghttp2.Lib.Ratelim Nghttp2.Lib.Extpri Nghttp2.Lib.Stream

abbrev versionTy := CTy.typedef "nghttp2_info" (.structTy "nghttp2_info")
abbrev baseProg := progOfTUs Nghttp2.contractedFiles

private abbrev versionInit := versionTU_global_version.init?.get (by rfl)
private abbrev fields : List (String × CTy) :=
  [("age", .int .i32), ("version_num", .int .i32),
   ("version_str", .ptr (.const_ (.int .i8))), ("proto_str", .ptr (.const_ (.int .i8)))]

private theorem baseProg_tags_info : baseProg.tags.lookup "nghttp2_info" = some (.structDef fields) := rfl
theorem baseProg_tags_len : baseProg.tags.length = 184 := rfl

private theorem object_size : max 1 (sizeofTy baseProg.tags (resolveDeclTy versionTU_global_version.ty versionTU_global_version.init?)) = 24 := by
  simp only [sizeofTy, sizeofAux, sizeofStructFields, alignofAux,
    resolveDeclTy, versionTU_global_version, baseProg_tags_len, baseProg_tags_info,
    fields, alignUp, IntKind.bytes, IntKind.align, IntKind.bits, memberBit, CTy.bitWidth?]
  rfl

private theorem object_align : max 1 (alignofTy baseProg.tags (resolveDeclTy versionTU_global_version.ty versionTU_global_version.init?)) = 8 := by
  simp only [alignofTy, alignofAux, alignofFields, resolveDeclTy, versionTU_global_version,
    baseProg_tags_len, baseProg_tags_info, fields, IntKind.align, IntKind.bytes, IntKind.bits]
  rfl

/-- The initialized blocks for errno, the version object, and both literals are allocated in order. -/
private abbrev errnoMem (e : UInt64) (he : e.toNat % 4 = 0) :=
  (Mem.empty.alloc 4 4 .rw .global e (fun _ => .byte 0) (by decide) (by decide) he).2
private abbrev objectMem (m : Mem) (g : UInt64) (hg : g.toNat % 8 = 0) :=
  (m.alloc 24 8 .rw .global g (fun _ => .byte 0) (by decide) (by decide) hg).2
private abbrev versionStrMem (m : Mem) (s : UInt64) :=
  (m.alloc 8 1 .ro .global s (fun i => .byte (("1.71.90".toUTF8[i]?).getD 0))
    (by decide) (by decide) (Nat.mod_one _)).2
private abbrev protoStrMem (m : Mem) (s : UInt64) :=
  (m.alloc 3 1 .ro .global s (fun i => .byte (("h2".toUTF8[i]?).getD 0))
    (by decide) (by decide) (Nat.mod_one _)).2

private def versionMem (e g s0 s1 : UInt64) (he : e.toNat % 4 = 0) (hg : g.toNat % 8 = 0) : Mem := Id.run do
  let m := objectMem (errnoMem e he) g hg
  let m := (m.writeBytes 1 0 (Mem.encodeInt .i32 1)).get (by rfl)
  let m := (m.writeBytes 1 4 (Mem.encodeInt .i32 0x01475a)).get (by rfl)
  let m := versionStrMem m s0
  let m := (m.writeBytes 1 8 (Mem.encodePtr 2 0)).get (by rfl)
  let m := protoStrMem m s1
  return (m.writeBytes 1 16 (Mem.encodePtr 3 0)).get (by rfl)

abbrev versionEnv : Env := [("version", 1, versionTy), ("errno", 0, .int .i32)]

abbrev linked : Prog := { baseProg with
  globalEnv := versionEnv
  fnStatics := fun _ => [] }

theorem linked_fns_calloc : linked.fns "calloc" = none := rfl
theorem linked_fns_free : linked.fns "free" = none := rfl
theorem linked_fns_memset : linked.fns "memset" = none := rfl
theorem linked_fns_memcpy : linked.fns "memcpy" = none := rfl
theorem linked_fns_memcmp : linked.fns "memcmp" = none := rfl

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

private theorem initStatics_empty_all (sb str : Nat → UInt64) (p0 : Prog) (gEnv : Env) :
    ∀ (fns : List FnDef) (idx ns : Nat) (m : Mem) (acc : List (String × Env)),
      (∀ f ∈ fns, collectFnStatics f.body = []) →
      (∀ k, (acc.lookup k).getD [] = []) →
      ∃ out, initProg.initStatics sb str p0 gEnv idx ns m acc fns = some (out, m) ∧
        ∀ k, (out.lookup k).getD [] = []
  | [], _, _, m, acc, _, hacc => ⟨acc, rfl, hacc⟩
  | f :: rest, idx, ns, m, acc, hall, hacc => by
    have hf : collectFnStatics f.body = [] := hall f (List.Mem.head _)
    have hacc' : ∀ k, (((f.name, []) :: acc).lookup k).getD [] = [] := by
      intro k
      by_cases hkf : (k == f.name) = true
      · simp [List.lookup, hkf]
      · simp only [List.lookup, hkf]; exact hacc k
    obtain ⟨out, hout, hlook⟩ :=
      initStatics_empty_all sb str p0 gEnv rest idx ns m ((f.name, []) :: acc)
        (fun g hg => hall g (List.Mem.tail _ hg)) hacc'
    refine ⟨out, ?_, hlook⟩
    simp only [initProg.initStatics, hf, List.foldlM_nil, bind, Option.bind, pure, Pure.pure]
    exact hout

private theorem all_fnStatics_empty :
    ((Nghttp2.contractedFiles.flatMap (·.items)).filterMap fun | .fnDef f => some f | _ => none).all
      (fun f => stmtNoStatic f.body) = true := by decide

private theorem baseProg_globals_eq : baseProg.globals = [(Linkage.static_, versionTU_global_version)] := rfl

theorem init_eq (gb sb str : Nat → UInt64) (eb : UInt64) :
    initProg Nghttp2.contractedFiles gb sb str eb =
      if he : eb.toNat % 4 = 0 then
        if hg : (gb 0).toNat % 8 = 0 then some
          (linked, versionEnv, versionMem eb (gb 0) (str 0) (str 1) he hg, {errnoBlk := 0})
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
      rw [baseProg_globals_eq]
      change (do
        let (b, ty, m, ns) ← allocVarInit baseProg [("errno", 0, .int .i32)]
          (errnoMem eb he) gb str 0 0 versionTU_global_version
        pure ([("version", b, ty), ("errno", 0, .int .i32)], m, ns))
    by_cases hg : (gb 0).toNat % 8 = 0
    · simp only [hg, ↓reduceDIte]
      let m := objectMem (errnoMem eb he) (gb 0) hg
      let m1 := (m.writeBytes 1 0 (Mem.encodeInt .i32 1)).get (by rfl)
      let m2 := (m1.writeBytes 1 4 (Mem.encodeInt .i32 0x01475a)).get (by rfl)
      let m3 := versionStrMem m2 (str 0)
      let m4 := (m3.writeBytes 1 8 (Mem.encodePtr 2 0)).get (by rfl)
      let m5 := protoStrMem m4 (str 1)
      have age : writeVal m 1 0 (.int .i32) (.int .i32 1) = some m1 := by
        change ((guard (decide ((gb 0).toNat % 4 == 0)) : Option Unit) >>= _) = _
        simp [show (gb 0).toNat % 4 = 0 by omega]
        <;> rfl
      have num : writeVal m1 1 4 (.int .i32) (.int .i32 0x01475a) = some m2 := by
        change ((guard (decide (((gb 0).toNat + 4) % 4 == 0)) : Option Unit) >>= _) = _
        simp [show ((gb 0).toNat + 4) % 4 = 0 by omega]
        <;> rfl
      have litVer : evalConstExpr baseProg [("errno", 0, .int .i32)] m2 str 0 (.strLit "1.71.90") =
          some (.ptr 2 0, .ptr (.const_ (.int .i8)), m3, 1) := by
        unfold evalConstExpr
        conv =>
          lhs
          arg 1
          change (if _h : (str 0).toNat % 1 = 0 then some (2, versionStrMem m2 (str 0)) else none)
          rw [dite_eq_left (Nat.mod_one _)]
        rfl
      have ptrVer : writeVal m3 1 8 (.ptr (.const_ (.int .i8))) (.ptr 2 0) = some m4 := by
        change ((guard (decide (((gb 0).toNat + 8) % 8 == 0)) : Option Unit) >>= _) = _
        simp [show ((gb 0).toNat + 8) % 8 = 0 by omega]
        <;> rfl
      have litProto : evalConstExpr baseProg [("errno", 0, .int .i32)] m4 str 1 (.strLit "h2") =
          some (.ptr 3 0, .ptr (.const_ (.int .i8)), m5, 2) := by
        unfold evalConstExpr
        conv =>
          lhs
          arg 1
          change (if _h : (str 1).toNat % 1 = 0 then some (3, protoStrMem m4 (str 1)) else none)
          rw [dite_eq_left (Nat.mod_one _)]
        rfl
      have ptrProto : writeVal m5 1 16 (.ptr (.const_ (.int .i8))) (.ptr 3 0) =
          some (versionMem eb (gb 0) (str 0) (str 1) he hg) := by
        change ((guard (decide (((gb 0).toNat + 16) % 8 == 0)) : Option Unit) >>= _) = _
        simp [show ((gb 0).toNat + 16) % 8 = 0 by omega]
        <;> rfl
      have hwrite : writeInitVal baseProg [("errno", 0, .int .i32)] m str 1 0 versionTy
          versionInit 0 = some (versionMem eb (gb 0) (str 0) (str 1) he hg, 2) := by
        change writeInitVal _ _ _ _ _ _ _ (.list _) _ = _
        rw [writeInitVal.eq_6 _ _ _ _ _ _ versionTy _ _ "nghttp2_info" rfl, baseProg_tags_info]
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
        rw [litVer]
        dsimp only
        rw (config := {transparency := .all}) [ptrVer]
        dsimp only
        rw [litProto]
        dsimp only
        rw (config := {transparency := .all}) [ptrProto]
      have hallocVer : allocVarInit baseProg [("errno", 0, .int .i32)]
          (errnoMem eb he) gb str 0 0 versionTU_global_version =
          some (1, versionTy, versionMem eb (gb 0) (str 0) (str 1) he hg, 2) := by
        unfold allocVarInit
        conv =>
          lhs
          dsimp only
          arg 1
          rw [object_size, object_align]
          change (if h : (gb 0).toNat % 8 = 0 then some (1, objectMem (errnoMem eb he) (gb 0) h) else none)
          rw [dite_eq_left hg]
        dsimp only [bind, Option.bind]
        change (writeInitVal baseProg [("errno", 0, .int .i32)] m str 1 0 versionTy versionInit 0 >>= _) = _
        rw [hwrite]
        rfl
      conv =>
        lhs
        arg 1
        arg 1
        rw [hallocVer]
      have hallEmpty : ∀ f ∈ ((Nghttp2.contractedFiles.flatMap (·.items)).filterMap fun | .fnDef f => some f | _ => none),
          collectFnStatics f.body = [] :=
        fun f hf => stmtNoStatic_sound f.body (List.all_eq_true.mp all_fnStatics_empty f hf)
      obtain ⟨out, hout, hlook⟩ := initStatics_empty_all sb str baseProg versionEnv _ 0 2
        (versionMem eb (gb 0) (str 0) (str 1) he hg) [] hallEmpty (fun _ => rfl)
      dsimp only [bind, Option.bind, pure, Pure.pure]
      erw [hout]
      simp only [linked, baseProg, Option.some.injEq, Prod.mk.injEq, and_true]
      congr 1
      exact funext hlook
    · simp only [hg, ↓reduceDIte]
      conv =>
        lhs
        arg 1
        arg 1
        unfold allocVarInit
        dsimp only
        arg 1
        rw [object_size, object_align]
        change (if h : (gb 0).toNat % 8 = 0 then some (1, objectMem (errnoMem eb he) (gb 0) h) else none)
      simp [hg]
  · rfl

theorem init_exists : ∃ gb sb str eb, (initProg Nghttp2.contractedFiles gb sb str eb).isSome := by
  refine ⟨fun _ => 4096, fun _ => 8192, fun _ => 12288, 16384, ?_⟩
  rw [init_eq]
  rfl

theorem init_linked {gb sb str eb prog env m0 os0}
    (hi : initProg Nghttp2.contractedFiles gb sb str eb = some (prog, env, m0, os0)) :
    prog = linked ∧ env = versionEnv ∧ os0 = { errnoBlk := 0 } := by
  rw [init_eq] at hi
  split at hi <;> try contradiction
  split at hi <;> try contradiction
  cases hi
  exact ⟨rfl, rfl, rfl⟩

/-- Linkage and the readable version fields in a client memory retaining the library blocks. -/
theorem init_facts {gb sb str eb prog env m0 os0}
    (hi : initProg Nghttp2.contractedFiles gb sb str eb = some (prog, env, m0, os0)) :
    prog.fns "nghttp2_version" = some versionTU_fn_nghttp2_version ∧
    prog.fnProtos "nghttp2_version" = some (versionTU_fn_nghttp2_version.retTy, [.int .i32], false) ∧
    (prog.fnStatics "nghttp2_version" ++ prog.globalEnv).lookup "version" = some (1, versionTy) ∧
    ∀ m, GlobalsKept os0.errnoBlk m0 m → VersionInfo prog.tags m (.ptr 1 0) := by
  rw [init_eq] at hi
  split at hi <;> try contradiction
  rename_i he
  split at hi <;> try contradiction
  rename_i hg
  cases hi
  refine ⟨rfl, rfl, rfl, ?_⟩
  intro m kept
  let m0 := versionMem eb (gb 0) (str 0) (str 1) he hg
  have hb : m.blocks 1 = m0.blocks 1 := kept 1 _ (by rfl) (by decide) rfl
  have hs0 : m.blocks 2 = m0.blocks 2 := kept 2 _ (by rfl) (by decide) rfl
  have hs1 : m.blocks 3 = m0.blocks 3 := kept 3 _ (by rfl) (by decide) rfl
  have layoutAge : fieldLayout? linked.tags (.structTy "nghttp2_info") "age" = some (0, .int .i32) := by
    simp only [fieldLayout?, CTy.unqual, findStructField, baseProg_tags_info, fields,
      memberBit, CTy.bitWidth?, alignofTy, alignofAux, alignUp, IntKind.align, IntKind.bytes, IntKind.bits]; rfl
  have layoutNum : fieldLayout? linked.tags (.structTy "nghttp2_info") "version_num" = some (4, .int .i32) := by
    simp only [fieldLayout?, CTy.unqual, findStructField, baseProg_tags_info, fields,
      memberBit, CTy.bitWidth?, alignofTy, alignofAux, sizeofTy, sizeofAux, alignUp, IntKind.align, IntKind.bytes, IntKind.bits]; rfl
  have layoutStr : fieldLayout? linked.tags (.structTy "nghttp2_info") "version_str" = some (8, .ptr (.const_ (.int .i8))) := by
    simp only [fieldLayout?, CTy.unqual, findStructField, baseProg_tags_info, fields,
      memberBit, CTy.bitWidth?, alignofTy, alignofAux, sizeofTy, sizeofAux, alignUp, IntKind.align, IntKind.bytes, IntKind.bits]; rfl
  have layoutProto : fieldLayout? linked.tags (.structTy "nghttp2_info") "proto_str" = some (16, .ptr (.const_ (.int .i8))) := by
    simp only [fieldLayout?, CTy.unqual, findStructField, baseProg_tags_info, fields,
      memberBit, CTy.bitWidth?, alignofTy, alignofAux, sizeofTy, sizeofAux, alignUp, IntKind.align, IntKind.bytes, IntKind.bits]; rfl
  unfold VersionInfo
  simp only [readField?, layoutAge, layoutNum, layoutStr, layoutProto, bind, Option.bind]
  refine ⟨?_, ?_, ⟨2, ?_, ?_⟩, ⟨3, ?_, ?_⟩⟩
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
    rw [hs0]
    rfl
  · unfold readVal
    simp only [CTy.unqual, bind, Option.bind, Mem.readBytes, hb]
    change ((guard (decide (((gb 0).toNat + 16) % 8 == 0)) : Option Unit) >>= _) = _
    simp [show ((gb 0).toNat + 16) % 8 = 0 by omega]
    <;> rfl
  · unfold Mem.readBytes
    rw [hs1]
    rfl

end Nghttp2.Proof

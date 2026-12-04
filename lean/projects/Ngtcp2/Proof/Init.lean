import Ngtcp2.Safety
import Ngtcp2.Proof.Linkage
import C99.Proof.GlobalBindings
import C99.Proof.InitNames

set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

namespace Ngtcp2.Proof

open C99 Machine C99.Sem C99.Spec C99.Proof Ngtcp2.Spec
open Ngtcp2.Version Ngtcp2.Mem

abbrev versionTy := CTy.typedef "ngtcp2_info" (.structTy "ngtcp2_info")
abbrev memTy := CTy.const_ (CTy.typedef "ngtcp2_mem" (.structTy "ngtcp2_mem"))
abbrev sizeTy := CTy.typedef "size_t" (.int .u64)

abbrev baseProg := progOfScopedTUs Ngtcp2.contractedFiles (some Linkage.scopes)

/-! ## Compositional Per-TU Tag, Enum, FnDef, and Proto Helpers -/

theorem collectTagEnv_append (a b : List TopItem) :
    collectTagEnv (a ++ b) = collectTagEnv a ++ collectTagEnv b :=
  List.filterMap_append

theorem collectTagEnv_flatMap (tus : List TU) :
    collectTagEnv (tus.flatMap (·.items)) = tus.flatMap (fun tu => collectTagEnv tu.items) := by
  induction tus with
  | nil => rfl
  | cons tu rest ih => simp [collectTagEnv_append, ih]

theorem lookup_append_some {α β : Type} [BEq α] {l1 l2 : List (α × β)} {k : α} {v : β}
    (h : l1.lookup k = some v) : (l1 ++ l2).lookup k = some v := by
  induction l1 with
  | nil => cases h
  | cons hd tl ih =>
    rcases hd with ⟨a, b⟩
    simp only [List.cons_append, List.lookup] at h ⊢
    cases hEq : (k == a) with
    | true => simp [hEq] at h ⊢; exact h
    | false => simp [hEq] at h ⊢; exact ih h

theorem lookup_append_none {α β : Type} [BEq α] {l1 l2 : List (α × β)} {k : α}
    (h : l1.lookup k = none) : (l1 ++ l2).lookup k = l2.lookup k := by
  induction l1 with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨a, b⟩
    simp only [List.cons_append, List.lookup] at h ⊢
    cases hEq : (k == a) with
    | true => simp only [hEq] at h; cases h
    | false => simp only [hEq] at h ⊢; exact ih h

private theorem enumConst_scan_append_none (items : List (String × Option Int))
    (t1 t2 : TypeEnv) (name : String) (nextVal : Int)
    (h1 : enumConst?.scan t1 name nextVal items = none)
    (hrec : enumConst? t1 name = none → enumConst? (t1 ++ t2) name = none) :
    enumConst?.scan (t1 ++ t2) name nextVal items = none := by
  induction items generalizing nextVal with
  | nil => simp only [enumConst?.scan] at h1 ⊢; exact hrec h1
  | cons hd tl ih =>
    rcases hd with ⟨k, v?⟩
    simp only [enumConst?.scan] at h1 ⊢
    split at h1
    · cases h1
    · next hne =>
      simp only [hne]
      exact ih _ h1

theorem enumConst?_append_none {t1 t2 : TypeEnv} {name : String}
    (h1 : enumConst? t1 name = none) (h2 : enumConst? t2 name = none) :
    enumConst? (t1 ++ t2) name = none := by
  induction t1 with
  | nil => exact h2
  | cons hd tl ih =>
    rcases hd with ⟨k, d⟩
    cases d with
    | structDef _ _ => simpa [enumConst?] using ih (by simpa [enumConst?] using h1)
    | unionDef _ _ => simpa [enumConst?] using ih (by simpa [enumConst?] using h1)
    | enumDef items _ =>
      simp only [List.cons_append, enumConst?] at h1 ⊢
      exact enumConst_scan_append_none items tl t2 name 0 h1 (fun h => ih h)

theorem enumConst?_flatMap_none {tus : List TU} {name : String}
    (h : ∀ tu ∈ tus, enumConst? (collectTagEnv tu.items) name = none) :
    enumConst? (collectTagEnv (tus.flatMap (·.items))) name = none := by
  rw [collectTagEnv_flatMap]
  induction tus with
  | nil => simp [enumConst?]
  | cons tu rest ih =>
    simp only [List.flatMap_cons]
    exact enumConst?_append_none (h tu (.head _)) (ih fun t ht => h t (.tail _ ht))

def tuFnDefs (tu : TU) : List (String × FnDef) := tu.items.filterMap LinkageLookup.functionEntry

def tuProtos (tu : TU) : List (String × FnSig) := tu.items.filterMap LinkageLookup.prototypeEntry

theorem baseProg_tags_eq :
    baseProg.tags = Ngtcp2.contractedFiles.flatMap (fun tu => collectTagEnv tu.items) :=
  collectTagEnv_flatMap Ngtcp2.contractedFiles

theorem baseProg_fns_eq (name : String) (h : Linkage.Stable name) :
    baseProg.fns name = (Ngtcp2.contractedFiles.flatMap tuFnDefs).lookup name := by
  have lk := LinkageLookup.prog_functions (Linkage.stable_checked h)
  rw [Linkage.prog_checked] at lk
  exact lk

theorem baseProg_fnProtos_eq (name : String) (h : Linkage.Stable name) :
    baseProg.fnProtos name = ((Ngtcp2.contractedFiles.flatMap tuProtos) ++ stdLibcProtos).lookup name := by
  have lk := LinkageLookup.prog_prototypes (Linkage.stable_checked h)
  rw [Linkage.prog_checked] at lk
  exact lk

/-- Look up a tag/function/proto in a flatMap of TUs by skipping earlier TUs cleanly. -/
theorem lookup_flatMap_cons_some {α β γ : Type} [BEq β] {f : α → List (β × γ)} {x : α} {xs : List α}
    {k : β} {v : γ} (h : (f x).lookup k = some v) :
    ((x :: xs).flatMap f).lookup k = some v := by
  simp only [List.flatMap_cons]; exact lookup_append_some h

theorem lookup_flatMap_cons_none {α β γ : Type} [BEq β] {f : α → List (β × γ)} {x : α} {xs : List α}
    {k : β} (h : (f x).lookup k = none) :
    ((x :: xs).flatMap f).lookup k = (xs.flatMap f).lookup k := by
  simp only [List.flatMap_cons]; exact lookup_append_none h

private theorem lookup_flatMap_prefix {α β γ : Type} [BEq β] {f : α → List (β × γ)}
    {xs rest : List α} {x : α} {k : β} {v : γ}
    (hnone : ∀ t ∈ xs, (f t).lookup k = none)
    (hsome : (f x).lookup k = some v) :
    ((xs ++ x :: rest).flatMap f).lookup k = some v := by
  induction xs with
  | nil => exact lookup_flatMap_cons_some hsome
  | cons t ts ih =>
    simp only [List.cons_append]
    rw [lookup_flatMap_cons_none (hnone t (.head _))]
    exact ih (fun y hy => hnone y (.tail _ hy))

theorem lookup_tags_of_prefix {tus : List TU} {tu : TU} {rest : List TU} {k : String} {v : TagDef}
    (hsplit : Ngtcp2.contractedFiles = tus ++ tu :: rest)
    (hnone : ∀ t ∈ tus, (collectTagEnv t.items).lookup k = none)
    (hsome : (collectTagEnv tu.items).lookup k = some v) :
    baseProg.tags.lookup k = some v := by
  rw [baseProg_tags_eq, hsplit]
  exact lookup_flatMap_prefix (f := fun (t : TU) => collectTagEnv t.items) hnone hsome

theorem lookup_fns_of_prefix {tus : List TU} {tu : TU} {rest : List TU} {k : String} {v : FnDef}
    (hsplit : Ngtcp2.contractedFiles = tus ++ tu :: rest)
    (hnone : ∀ t ∈ tus, (tuFnDefs t).lookup k = none)
    (hsome : (tuFnDefs tu).lookup k = some v)
    (hstable : Linkage.Stable k := by decide) :
    baseProg.fns k = some v := by
  rw [baseProg_fns_eq k hstable, hsplit]
  exact lookup_flatMap_prefix (f := tuFnDefs) hnone hsome

theorem lookup_protos_of_prefix {tus : List TU} {tu : TU} {rest : List TU} {k : String} {v : FnSig}
    (hsplit : Ngtcp2.contractedFiles = tus ++ tu :: rest)
    (hnone : ∀ t ∈ tus, (tuProtos t).lookup k = none)
    (hsome : (tuProtos tu).lookup k = some v)
    (hstable : Linkage.Stable k := by decide) :
    baseProg.fnProtos k = some v := by
  rw [baseProg_fnProtos_eq k hstable, hsplit]
  exact lookup_append_some (lookup_flatMap_prefix (f := tuProtos) hnone hsome)

/-! ## Global Object Sizes & Alignments (Symbolic Fuel) -/

private abbrev versionInit := versionTU_global_version.init?.get (by rfl)
private abbrev memDefaultInit := Mem.sourceTU_global_mem_default.init?.get (by rfl)

private abbrev infoFields : List (String × CTy) :=
  [("age", .int .i32), ("version_num", .int .i32), ("version_str", .ptr (.const_ (.int .i8)))]

private abbrev memFields : List (String × CTy) :=
  [("user_data", .ptr .void),
   ("malloc", .typedef "ngtcp2_malloc" (.fnPtr (.ptr .void) [sizeTy, .ptr .void] false)),
   ("free", .typedef "ngtcp2_free" (.fnPtr .void [.ptr .void, .ptr .void] false)),
   ("calloc", .typedef "ngtcp2_calloc" (.fnPtr (.ptr .void) [sizeTy, sizeTy, .ptr .void] false)),
   ("realloc", .typedef "ngtcp2_realloc" (.fnPtr (.ptr .void) [.ptr .void, sizeTy, .ptr .void] false))]

private abbrev u8Ty := CTy.typedef "uint8_t" (CTy.typedef "__uint8_t" (.int .u8))
private abbrev u16Ty := CTy.typedef "uint16_t" (CTy.typedef "__uint16_t" (.int .u16))
private abbrev u32Ty := CTy.typedef "uint32_t" (CTy.typedef "__uint32_t" (.int .u32))
private abbrev oplEntryTy := CTy.typedef "ngtcp2_opl_entry" (.structTy "ngtcp2_opl_entry")
private abbrev kslNodeTy := CTy.typedef "ngtcp2_ksl_node" (.structTy "ngtcp2_ksl_node")
private abbrev kslBlkTy := CTy.typedef "ngtcp2_ksl_blk" (.structTy "ngtcp2_ksl_blk")

private abbrev oplEntryFields : List (String × CTy) := [("next", .ptr oplEntryTy)]
private abbrev kslNodeFields : List (String × CTy) :=
  [("", .anonUnion [("blk", .ptr kslBlkTy), ("data", .ptr .void)])]
private abbrev kslBlkFields : List (String × CTy) :=
  [("", .anonUnion [
    ("", .anonStruct [
      ("next", .ptr kslBlkTy), ("prev", .ptr kslBlkTy),
      ("nodes", .array kslNodeTy (some 32)),
      ("keys", .ptr u8Ty), ("n", u32Ty), ("aligned_keylen", u16Ty), ("leaf", u8Ty)]),
    ("oplent", oplEntryTy)])]

private theorem baseProg_tags_ge4 : ∃ n, baseProg.tags.length = n + 4 := by
  have h1 : (collectTagEnv Version.versionABI.items).length = 1 := rfl
  have h2 : (collectTagEnv Mem.sourceTU.items).length = 1 := rfl
  have h3 : 2 ≤ (collectTagEnv Pkt.sourceTU.items).length := by decide
  have hge : 4 ≤ baseProg.tags.length := by
    rw [baseProg_tags_eq]
    simp only [Ngtcp2.contractedFiles, List.flatMap_cons, List.length_append, h1, h2]
    omega
  exact ⟨baseProg.tags.length - 4, by omega⟩

private theorem lookup_info : baseProg.tags.lookup "ngtcp2_info" = some (.structDef infoFields) :=
  lookup_tags_of_prefix (tus := []) (tu := Version.versionABI) rfl (fun _ h => by cases h) rfl

private theorem lookup_mem : baseProg.tags.lookup "ngtcp2_mem" = some (.structDef memFields) :=
  lookup_tags_of_prefix
    (tus := [Version.versionABI, Version.versionTU, Err.sourceTU]) (tu := Mem.sourceTU) rfl
    (by intro t ht; simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
        rcases ht with rfl | rfl | rfl <;> rfl)
    rfl

private theorem lookup_ksl_blk : baseProg.tags.lookup "ngtcp2_ksl_blk" = some (.structDef kslBlkFields) :=
  lookup_tags_of_prefix
    (tus := [Version.versionABI, Version.versionTU, Err.sourceTU, Mem.sourceTU, Conv.sourceTU,
      Pkt.sourceTU, Range.sourceTU, Buf.sourceTU, Addr.sourceTU, Cid.sourceTU, Pq.sourceTU,
      Pv.sourceTU, Pmtud.sourceTU, Ringbuf.sourceTU, Map.sourceTU])
    (tu := Ksl.sourceTU) rfl
    (by intro t ht; simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
        rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl)
    rfl

private theorem lookup_ksl_node : baseProg.tags.lookup "ngtcp2_ksl_node" = some (.structDef kslNodeFields) :=
  lookup_tags_of_prefix
    (tus := [Version.versionABI, Version.versionTU, Err.sourceTU, Mem.sourceTU, Conv.sourceTU,
      Pkt.sourceTU, Range.sourceTU, Buf.sourceTU, Addr.sourceTU, Cid.sourceTU, Pq.sourceTU,
      Pv.sourceTU, Pmtud.sourceTU, Ringbuf.sourceTU, Map.sourceTU])
    (tu := Ksl.sourceTU) rfl
    (by intro t ht; simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
        rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl)
    rfl

private theorem lookup_opl_entry : baseProg.tags.lookup "ngtcp2_opl_entry" = some (.structDef oplEntryFields) :=
  lookup_tags_of_prefix
    (tus := [Version.versionABI, Version.versionTU, Err.sourceTU, Mem.sourceTU, Conv.sourceTU,
      Pkt.sourceTU, Range.sourceTU, Buf.sourceTU, Addr.sourceTU, Cid.sourceTU, Pq.sourceTU,
      Pv.sourceTU, Pmtud.sourceTU, Ringbuf.sourceTU, Map.sourceTU])
    (tu := Ksl.sourceTU) rfl
    (by intro t ht; simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
        rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl)
    rfl

private theorem object_size :
    max 1 (sizeofTy baseProg.tags (resolveDeclTy versionTU_global_version.ty versionTU_global_version.init?)) = 16 := by
  obtain ⟨n, hn⟩ := baseProg_tags_ge4
  simp only [sizeofTy, hn, sizeofAux, sizeofStructFields, alignofAux,
    resolveDeclTy, versionTU_global_version, lookup_info,
    alignUp, IntKind.bytes, IntKind.align, IntKind.bits]
  rfl

private theorem object_align :
    max 1 (alignofTy baseProg.tags (resolveDeclTy versionTU_global_version.ty versionTU_global_version.init?)) = 8 := by
  obtain ⟨n, hn⟩ := baseProg_tags_ge4
  simp only [alignofTy, hn, alignofAux, alignofFields,
    resolveDeclTy, versionTU_global_version, lookup_info,
    IntKind.align, IntKind.bytes, IntKind.bits]
  rfl

private theorem mem_object_size :
    max 1 (sizeofTy baseProg.tags (resolveDeclTy Mem.sourceTU_global_mem_default.ty Mem.sourceTU_global_mem_default.init?)) = 40 := by
  obtain ⟨n, hn⟩ := baseProg_tags_ge4
  simp only [sizeofTy, hn, sizeofAux, sizeofStructFields, alignofAux,
    resolveDeclTy, Mem.sourceTU_global_mem_default, lookup_mem, alignUp]
  rfl

private theorem mem_object_align :
    max 1 (alignofTy baseProg.tags (resolveDeclTy Mem.sourceTU_global_mem_default.ty Mem.sourceTU_global_mem_default.init?)) = 8 := by
  obtain ⟨n, hn⟩ := baseProg_tags_ge4
  simp only [alignofTy, hn, alignofAux, alignofFields,
    resolveDeclTy, Mem.sourceTU_global_mem_default, lookup_mem]
  rfl

private theorem pmtud_object_size :
    max 1 (sizeofTy baseProg.tags (resolveDeclTy Pmtud.sourceTU_global_pmtud_default_probes.ty Pmtud.sourceTU_global_pmtud_default_probes.init?)) = 8 := by
  obtain ⟨n, hn⟩ := baseProg_tags_ge4
  simp only [sizeofTy, hn, sizeofAux, resolveDeclTy, Pmtud.sourceTU_global_pmtud_default_probes,
    IntKind.bytes, IntKind.bits]
  rfl

private theorem pmtud_object_align :
    max 1 (alignofTy baseProg.tags (resolveDeclTy Pmtud.sourceTU_global_pmtud_default_probes.ty Pmtud.sourceTU_global_pmtud_default_probes.init?)) = 2 := by
  obtain ⟨n, hn⟩ := baseProg_tags_ge4
  simp only [alignofTy, hn, alignofAux, resolveDeclTy, Pmtud.sourceTU_global_pmtud_default_probes,
    IntKind.align, IntKind.bytes, IntKind.bits]
  rfl

private theorem avail_object_size :
    max 1 (sizeofTy baseProg.tags (resolveDeclTy Conn.sourceTU_global_server_default_available_versions.ty Conn.sourceTU_global_server_default_available_versions.init?)) = 4 := by
  obtain ⟨n, hn⟩ := baseProg_tags_ge4
  simp only [sizeofTy, hn, sizeofAux, resolveDeclTy, Conn.sourceTU_global_server_default_available_versions,
    IntKind.bytes, IntKind.bits]
  rfl

private theorem avail_object_align :
    max 1 (alignofTy baseProg.tags (resolveDeclTy Conn.sourceTU_global_server_default_available_versions.ty Conn.sourceTU_global_server_default_available_versions.init?)) = 1 := by
  obtain ⟨n, hn⟩ := baseProg_tags_ge4
  simp only [alignofTy, hn, alignofAux, resolveDeclTy, Conn.sourceTU_global_server_default_available_versions,
    IntKind.align, IntKind.bytes, IntKind.bits]
  rfl

private theorem null_blk_object_size :
    max 1 (sizeofTy baseProg.tags (resolveDeclTy Ksl.sourceTU_global_null_blk.ty Ksl.sourceTU_global_null_blk.init?)) = 288 := by
  obtain ⟨n, hn⟩ := baseProg_tags_ge4
  simp only [sizeofTy, hn, sizeofAux, sizeofStructFields, sizeofUnionFields, alignofAux, alignofFields,
    resolveDeclTy, Ksl.sourceTU_global_null_blk, lookup_ksl_blk, lookup_ksl_node, lookup_opl_entry,
    alignUp, IntKind.bytes, IntKind.align, IntKind.bits, memberBit, CTy.bitWidth?]
  rfl

private theorem null_blk_object_align :
    max 1 (alignofTy baseProg.tags (resolveDeclTy Ksl.sourceTU_global_null_blk.ty Ksl.sourceTU_global_null_blk.init?)) = 8 := by
  obtain ⟨n, hn⟩ := baseProg_tags_ge4
  simp only [alignofTy, hn, alignofAux, alignofFields,
    resolveDeclTy, Ksl.sourceTU_global_null_blk, lookup_ksl_blk, lookup_ksl_node, lookup_opl_entry,
    IntKind.align, IntKind.bytes, IntKind.bits]
  rfl

/-! ## Function-Local Static Checker (All 19 Contracted TUs Have Zero Static Locals) -/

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
    simp only [stmtNoStatic, Bool.not_eq_true'] at h; simp [collectFnStatics, h]
  | .decls ds, h => by
    simp only [stmtNoStatic] at h; rw [collectFnStatics]; exact filter_empty_of_all_not _ ds h
  | .block ss, h => by
    simp only [stmtNoStatic] at h; rw [collectFnStatics]; exact stmtsNoStatic_sound ss h
  | .ifStmt _ t f?, h => by
    cases f? with
    | none => simp only [stmtNoStatic, Bool.and_true] at h; rw [collectFnStatics, stmtNoStatic_sound t h]; rfl
    | some f => simp only [stmtNoStatic, Bool.and_eq_true] at h; rw [collectFnStatics, stmtNoStatic_sound t h.1]; exact stmtNoStatic_sound f h.2
  | .whileStmt _ b, h | .doWhileStmt b _, h | .forStmt _ _ _ b, h | .switchStmt _ b, h
  | .caseStmt _ b, h | .defaultStmt b, h | .labelStmt _ b, h => by
    simp only [stmtNoStatic] at h; rw [collectFnStatics]; exact stmtNoStatic_sound b h
  | .nop, _ | .expr _, _ | .breakStmt, _ | .continueStmt, _ | .gotoStmt _, _ | .returnStmt _, _
  | .fallthrough, _ | .asmStmt _ _ _ _, _ => by simp [collectFnStatics]

private theorem stmtsNoStatic_sound : ∀ ss : List CStmt, stmtsNoStatic ss = true → ss.flatMap collectFnStatics = []
  | [], _ => rfl
  | s :: ss, h => by
    simp only [stmtsNoStatic, Bool.and_eq_true] at h
    simp [List.flatMap_cons, stmtNoStatic_sound s h.1, stmtsNoStatic_sound ss h.2]
end

private def tuNoStatic (tu : TU) : Bool :=
  tu.items.all fun
    | .fnDef f => stmtNoStatic f.body
    | _ => true

private theorem tu_noStatic_versionABI : tuNoStatic Version.versionABI = true := by decide
private theorem tu_noStatic_versionTU : tuNoStatic Version.versionTU = true := by decide
private theorem tu_noStatic_err : tuNoStatic Err.sourceTU = true := by decide
private theorem tu_noStatic_mem : tuNoStatic Mem.sourceTU = true := by decide
private theorem tu_noStatic_conv : tuNoStatic Conv.sourceTU = true := by decide
private theorem tu_noStatic_pkt : tuNoStatic Pkt.sourceTU = true := by decide
private theorem tu_noStatic_range : tuNoStatic Range.sourceTU = true := by decide
private theorem tu_noStatic_buf : tuNoStatic Buf.sourceTU = true := by decide
private theorem tu_noStatic_addr : tuNoStatic Addr.sourceTU = true := by decide
private theorem tu_noStatic_cid : tuNoStatic Cid.sourceTU = true := by decide
private theorem tu_noStatic_pq : tuNoStatic Pq.sourceTU = true := by decide
private theorem tu_noStatic_pv : tuNoStatic Pv.sourceTU = true := by decide
private theorem tu_noStatic_pmtud : tuNoStatic Pmtud.sourceTU = true := by decide
private theorem tu_noStatic_ringbuf : tuNoStatic Ringbuf.sourceTU = true := by decide
private theorem tu_noStatic_map : tuNoStatic Map.sourceTU = true := by decide
private theorem tu_noStatic_ksl : tuNoStatic Ksl.sourceTU = true := by decide
private theorem tu_noStatic_log : tuNoStatic Log.sourceTU = true := by decide
private theorem tu_noStatic_opl : tuNoStatic Opl.sourceTU = true := by decide
private theorem tu_noStatic_conn : tuNoStatic Conn.sourceTU = true := by decide

private theorem raw_contracted_noStatic :
    ∀ f ∈ (Ngtcp2.contractedFiles.flatMap (·.items)).filterMap (fun | .fnDef f => some f | _ => none),
      collectFnStatics f.body = [] := by
  have hall : Ngtcp2.contractedFiles.all tuNoStatic = true := by
    simp [Ngtcp2.contractedFiles, tu_noStatic_versionABI, tu_noStatic_versionTU,
      tu_noStatic_err, tu_noStatic_mem, tu_noStatic_conv, tu_noStatic_pkt,
      tu_noStatic_range, tu_noStatic_buf, tu_noStatic_addr, tu_noStatic_cid,
      tu_noStatic_pq, tu_noStatic_pv, tu_noStatic_pmtud, tu_noStatic_ringbuf,
      tu_noStatic_map, tu_noStatic_ksl, tu_noStatic_log, tu_noStatic_opl, tu_noStatic_conn]
  intro f hf
  rw [List.mem_filterMap] at hf
  rcases hf with ⟨item, hmem, hsome⟩
  rw [List.mem_flatMap] at hmem
  rcases hmem with ⟨tu, htu, hitem⟩
  have htuOK := List.all_eq_true.mp hall tu htu
  have hitemOK := List.all_eq_true.mp htuOK item hitem
  cases item with
  | fnDef g =>
    simp only [Option.some.injEq] at hsome; subst hsome
    exact stmtNoStatic_sound g.body hitemOK
  | _ => cases hsome

private abbrev linkedFiles := Linkage.scopes.map Prod.fst

private theorem linkedFiles_eq : linkTUs Ngtcp2.contractedFiles = linkedFiles := by
  simp [linkTUs, Linkage.scopes_checked, linkedFiles]

private def linkedFnDefs : List FnDef :=
  (linkedFiles.flatMap (·.items)).filterMap fun | .fnDef f => some f | _ => none

private theorem all_contracted_noStatic :
    ∀ f ∈ linkedFnDefs, collectFnStatics f.body = [] := by
  have hn := collectFnStatics_linkTUs_of_all raw_contracted_noStatic
  rw [linkedFiles_eq] at hn
  exact hn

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

/-! ## Step 1 (`version`) and Step 2 (`mem_default`) Global Initialization -/

private abbrev errnoMem (e : UInt64) (he : e.toNat % 4 = 0) :=
  (Mem.empty.alloc 4 4 .rw .global e (fun _ => .byte 0) (by decide) (by decide) he).2
private abbrev versionObjMem (m : Mem) (g : UInt64) (hg : g.toNat % 8 = 0) :=
  (m.alloc 16 8 .rw .global g (fun _ => .byte 0) (by decide) (by decide) hg).2
private abbrev stringMem (m : Mem) (s : UInt64) :=
  (m.alloc 8 1 .ro .global s (fun i => .byte (("1.26.90".toUTF8[i]?).getD 0))
    (by decide) (by decide) (Nat.mod_one _)).2
private abbrev memDefaultObjMem (m : Mem) (g : UInt64) (hg : g.toNat % 8 = 0) :=
  (m.alloc 40 8 .rw .global g (fun _ => .byte 0) (by decide) (by decide) hg).2

private def markRo (m : Mem) (bid : BlockId) : Mem :=
  { m with
    blocks := fun x => if x == bid then (m.blocks bid).map ({ · with perm := .ro }) else m.blocks x
    fresh := fun x hx => by
      by_cases hxb : x == bid
      · have heq : x = bid := beq_iff_eq.mp hxb; subst heq; simp [m.fresh x hx]
      · simp [hxb, m.fresh x hx] }

private def versionMem (e g s : UInt64) (he : e.toNat % 4 = 0) (hg : g.toNat % 8 = 0) : Mem := Id.run do
  let m := versionObjMem (errnoMem e he) g hg
  let m := (m.writeBytes 1 0 (Mem.encodeInt .i32 1)).get (by rfl)
  let m := (m.writeBytes 1 4 (Mem.encodeInt .i32 0x011a5a)).get (by rfl)
  let m := stringMem m s
  return (m.writeBytes 1 8 (Mem.encodePtr 2 0)).get (by rfl)

private def memDefaultMem (e g0 g1 s : UInt64) (he : e.toNat % 4 = 0)
    (hg0 : g0.toNat % 8 = 0) (hg1 : g1.toNat % 8 = 0) : Mem := Id.run do
  let m := memDefaultObjMem (versionMem e g0 s he hg0) g1 hg1
  let m := (m.writeBytes 3 0 Mem.encodeNull).get (by rfl)
  let m := (m.writeBytes 3 8 (Mem.encodeFnPtr "default_malloc")).get (by rfl)
  let m := (m.writeBytes 3 16 (Mem.encodeFnPtr "default_free")).get (by rfl)
  let m := (m.writeBytes 3 24 (Mem.encodeFnPtr "default_calloc")).get (by rfl)
  let m := (m.writeBytes 3 32 (Mem.encodeFnPtr "default_realloc")).get (by rfl)
  return markRo m 3

private abbrev versionEnv : Env := [("version", 1, versionTy), ("errno", 0, .int .i32)]
private abbrev memEnv : Env := [("mem_default", 3, memTy), ("version", 1, versionTy), ("errno", 0, .int .i32)]

private theorem alloc_version_eq (gb str : Nat → UInt64) (eb : UInt64) (he : eb.toNat % 4 = 0) :
    allocVarInit baseProg (bindTUScope [("errno", 0, .int .i32)] [("errno", 0, .int .i32)] (baseProg.globalFnScope versionTU_global_version.name)) (errnoMem eb he) gb str 0 0 versionTU_global_version =
      if hg : (gb 0).toNat % 8 = 0 then
        some (1, versionTy, versionMem eb (gb 0) (str 0) he hg, 1)
      else none := by
  conv =>
    lhs
    unfold allocVarInit
    dsimp only
    arg 1
    rw [object_size, object_align]
    change (if h : (gb 0).toNat % 8 = 0 then some (1, versionObjMem (errnoMem eb he) (gb 0) h) else none)
  split
  · rename_i hg
    let m := versionObjMem (errnoMem eb he) (gb 0) hg
    let m1 := (m.writeBytes 1 0 (Mem.encodeInt .i32 1)).get (by rfl)
    let m2 := (m1.writeBytes 1 4 (Mem.encodeInt .i32 0x011a5a)).get (by rfl)
    let m3 := stringMem m2 (str 0)
    have age : writeVal m 1 0 (.int .i32) (.int .i32 1) = some m1 := by
      change ((guard (decide ((gb 0).toNat % 4 == 0)) : Option Unit) >>= _) = _
      simp [show (gb 0).toNat % 4 = 0 by omega] <;> rfl
    have num : writeVal m1 1 4 (.int .i32) (.int .i32 0x011a5a) = some m2 := by
      change ((guard (decide (((gb 0).toNat + 4) % 4 == 0)) : Option Unit) >>= _) = _
      simp [show ((gb 0).toNat + 4) % 4 = 0 by omega] <;> rfl
    have ptr : writeVal m3 1 8 (.ptr (.const_ (.int .i8))) (.ptr 2 0) = some (versionMem eb (gb 0) (str 0) he hg) := by
      change ((guard (decide (((gb 0).toNat + 8) % 8 == 0)) : Option Unit) >>= _) = _
      simp [show ((gb 0).toNat + 8) % 8 = 0 by omega] <;> rfl
    have lit : evalConstExpr baseProg (bindTUScope [("errno", 0, .int .i32)] [("errno", 0, .int .i32)] (baseProg.globalFnScope versionTU_global_version.name)) m2 str 0 (.strLit "1.26.90") =
        some (.ptr 2 0, .ptr (.const_ (.int .i8)), m3, 1) := by
      unfold evalConstExpr
      conv =>
        lhs; arg 1
        change (if _h : (str 0).toNat % 1 = 0 then some (2, stringMem m2 (str 0)) else none)
        rw [dite_eq_left (Nat.mod_one _)]
      rfl
    have hwrite : writeInitVal baseProg (bindTUScope [("errno", 0, .int .i32)] [("errno", 0, .int .i32)] (baseProg.globalFnScope versionTU_global_version.name)) m str 1 0 versionTy
        versionInit 0 = some (versionMem eb (gb 0) (str 0) he hg, 1) := by
      change writeInitVal _ _ _ _ _ _ _ (.list _) _ = _
      rw [writeInitVal.eq_6 _ _ _ _ _ _ versionTy _ _ "ngtcp2_info" rfl, lookup_info]
      obtain ⟨n, hn⟩ := baseProg_tags_ge4
      simp only [writeInitFields, nextInitMember, alignofTy, alignofAux, sizeofTy, sizeofAux, hn,
        alignUp, IntKind.align, IntKind.bytes, IntKind.bits, bind, Option.bind]
      simp only [show max 1 (32 / 8) = 4 from rfl, show max 1 8 = 8 from rfl,
        show (32 : Nat) / 8 = 4 from rfl]
      simp only [writeInitVal.eq_def, CTy.unqual, evalConstExpr.eq_2, CTy.stripConst,
        bind, Option.bind, Option.map]
      rw (config := {transparency := .all}) [age]; dsimp only
      rw (config := {transparency := .all}) [num]; dsimp only
      rw [lit]; dsimp only
      rw (config := {transparency := .all}) [ptr]
    dsimp only [bind, Option.bind, versionTU_global_version, resolveDeclTy]
    rw (config := {transparency := .all}) [hwrite]
    rfl
  · rfl

private def noEnumConst (ts : TypeEnv) (name : String) : Bool :=
  ts.all fun
    | (_, .enumDef items _) => items.all fun (k, _) => k != name
    | _ => true

private theorem noEnumConst_scan_sound (items : List (String × Option Int))
    (rest : TypeEnv) (name : String) (nextVal : Int)
    (hi : items.all (fun (k, _) => k != name) = true)
    (hr : enumConst? rest name = none) :
    enumConst?.scan rest name nextVal items = none := by
  induction items generalizing nextVal with
  | nil => simpa [enumConst?.scan] using hr
  | cons hd tl ih =>
    rcases hd with ⟨k, v?⟩
    simp only [List.all_cons, Bool.and_eq_true, bne_iff_ne] at hi
    simp only [enumConst?.scan]
    have hneq : (k == name) = false := beq_false_of_ne hi.1
    simp only [hneq, Bool.false_eq_true, ↓reduceIte]
    exact ih _ hi.2

private theorem noEnumConst_sound (ts : TypeEnv) (name : String)
    (h : noEnumConst ts name = true) : enumConst? ts name = none := by
  induction ts with
  | nil => simp [enumConst?]
  | cons hd tl ih =>
    rcases hd with ⟨k, d⟩
    simp only [noEnumConst, List.all_cons, Bool.and_eq_true] at h
    cases d with
    | structDef _ _ => simpa [enumConst?] using ih h.2
    | unionDef _ _ => simpa [enumConst?] using ih h.2
    | enumDef items _ =>
      simp only [enumConst?]
      exact noEnumConst_scan_sound items tl name 0 h.1 (ih h.2)

private theorem enum_none_all (name : String)
    (h : ∀ tu ∈ Ngtcp2.contractedFiles, noEnumConst (collectTagEnv tu.items) name = true) :
    enumConst? baseProg.tags name = none :=
  enumConst?_flatMap_none (fun tu htu => noEnumConst_sound _ _ (h tu htu))

private theorem enum_none_default_malloc : enumConst? baseProg.tags "default_malloc" = none := by
  apply enum_none_all; intro tu htu
  simp only [Ngtcp2.contractedFiles, List.mem_cons, List.not_mem_nil, or_false] at htu
  rcases htu with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem enum_none_default_free : enumConst? baseProg.tags "default_free" = none := by
  apply enum_none_all; intro tu htu
  simp only [Ngtcp2.contractedFiles, List.mem_cons, List.not_mem_nil, or_false] at htu
  rcases htu with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem enum_none_default_calloc : enumConst? baseProg.tags "default_calloc" = none := by
  apply enum_none_all; intro tu htu
  simp only [Ngtcp2.contractedFiles, List.mem_cons, List.not_mem_nil, or_false] at htu
  rcases htu with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem enum_none_default_realloc : enumConst? baseProg.tags "default_realloc" = none := by
  apply enum_none_all; intro tu htu
  simp only [Ngtcp2.contractedFiles, List.mem_cons, List.not_mem_nil, or_false] at htu
  rcases htu with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem proto_default_malloc :
    baseProg.fnProtos "default_malloc" = some (.ptr .void, [sizeTy, .ptr .void], false) :=
  lookup_protos_of_prefix
    (tus := [Version.versionABI, Version.versionTU, Err.sourceTU]) (tu := Mem.sourceTU) rfl
    (by intro t ht; simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
        rcases ht with rfl | rfl | rfl <;> rfl)
    rfl

private theorem proto_default_free :
    baseProg.fnProtos "default_free" = some (.void, [.ptr .void, .ptr .void], false) :=
  lookup_protos_of_prefix
    (tus := [Version.versionABI, Version.versionTU, Err.sourceTU]) (tu := Mem.sourceTU) rfl
    (by intro t ht; simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
        rcases ht with rfl | rfl | rfl <;> rfl)
    rfl

private theorem proto_default_calloc :
    baseProg.fnProtos "default_calloc" = some (.ptr .void, [sizeTy, sizeTy, .ptr .void], false) :=
  lookup_protos_of_prefix
    (tus := [Version.versionABI, Version.versionTU, Err.sourceTU]) (tu := Mem.sourceTU) rfl
    (by intro t ht; simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
        rcases ht with rfl | rfl | rfl <;> rfl)
    rfl

private theorem proto_default_realloc :
    baseProg.fnProtos "default_realloc" = some (.ptr .void, [.ptr .void, sizeTy, .ptr .void], false) :=
  lookup_protos_of_prefix
    (tus := [Version.versionABI, Version.versionTU, Err.sourceTU]) (tu := Mem.sourceTU) rfl
    (by intro t ht; simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
        rcases ht with rfl | rfl | rfl <;> rfl)
    rfl

private theorem mem_default_function_scope : baseProg.globalFnScope Mem.sourceTU_global_mem_default.name = [] := by
  rfl

private theorem alloc_mem_default_eq (gb str : Nat → UInt64) (eb : UInt64)
    (he : eb.toNat % 4 = 0) (hg0 : (gb 0).toNat % 8 = 0) :
    allocVarInit baseProg (bindTUScope versionEnv versionEnv (baseProg.globalFnScope Mem.sourceTU_global_mem_default.name)) (versionMem eb (gb 0) (str 0) he hg0) gb str 1 1 Mem.sourceTU_global_mem_default =
      if hg1 : (gb 1).toNat % 8 = 0 then
        some (3, memTy, memDefaultMem eb (gb 0) (gb 1) (str 0) he hg0 hg1, 1)
      else none := by
  rw [mem_default_function_scope, bindTUScope.eq_1]
  conv =>
    lhs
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
    let mm5 := (mm4.writeBytes 3 32 (Mem.encodeFnPtr "default_realloc")).get (by rfl)
    have hnull : writeVal mm0 3 0 (.ptr .void) (.int .i32 0) = some mm1 := by
      change ((guard (decide ((gb 1).toNat % 8 == 0)) : Option Unit) >>= _) = _
      simp [show (gb 1).toNat % 8 = 0 by omega] <;> rfl
    have hm_fn : writeVal mm1 3 8 (.typedef "ngtcp2_malloc" (.fnPtr (.ptr .void) [sizeTy, .ptr .void] false))
        (.fnPtr "default_malloc") = some mm2 := by
      change ((guard (decide (((gb 1).toNat + 8) % 8 == 0)) : Option Unit) >>= _) = _
      simp [show ((gb 1).toNat + 8) % 8 = 0 by omega] <;> rfl
    have hf_fn : writeVal mm2 3 16 (.typedef "ngtcp2_free" (.fnPtr .void [.ptr .void, .ptr .void] false))
        (.fnPtr "default_free") = some mm3 := by
      change ((guard (decide (((gb 1).toNat + 16) % 8 == 0)) : Option Unit) >>= _) = _
      simp [show ((gb 1).toNat + 16) % 8 = 0 by omega] <;> rfl
    have hc_fn : writeVal mm3 3 24 (.typedef "ngtcp2_calloc" (.fnPtr (.ptr .void) [sizeTy, sizeTy, .ptr .void] false))
        (.fnPtr "default_calloc") = some mm4 := by
      change ((guard (decide (((gb 1).toNat + 24) % 8 == 0)) : Option Unit) >>= _) = _
      simp [show ((gb 1).toNat + 24) % 8 = 0 by omega] <;> rfl
    have hr_fn : writeVal mm4 3 32 (.typedef "ngtcp2_realloc" (.fnPtr (.ptr .void) [.ptr .void, sizeTy, .ptr .void] false))
        (.fnPtr "default_realloc") = some mm5 := by
      change ((guard (decide (((gb 1).toNat + 32) % 8 == 0)) : Option Unit) >>= _) = _
      simp [show ((gb 1).toNat + 32) % 8 = 0 by omega] <;> rfl
    have he0 : evalConstExpr baseProg versionEnv mm0 str 1 (.lit 0) =
        some (.int .i32 0, .int .i32, mm0, 1) := rfl
    have he1 : evalConstExpr baseProg versionEnv mm1 str 1 (.var "default_malloc") =
        some (.fnPtr "default_malloc", .fnPtr (.ptr .void) [sizeTy, .ptr .void] false, mm1, 1) := by
      unfold evalConstExpr; dsimp only [versionEnv, List.lookup]
      rw [enum_none_default_malloc, proto_default_malloc]; rfl
    have he2 : evalConstExpr baseProg versionEnv mm2 str 1 (.var "default_free") =
        some (.fnPtr "default_free", .fnPtr .void [.ptr .void, .ptr .void] false, mm2, 1) := by
      unfold evalConstExpr; dsimp only [versionEnv, List.lookup]
      rw [enum_none_default_free, proto_default_free]; rfl
    have he3 : evalConstExpr baseProg versionEnv mm3 str 1 (.var "default_calloc") =
        some (.fnPtr "default_calloc", .fnPtr (.ptr .void) [sizeTy, sizeTy, .ptr .void] false, mm3, 1) := by
      unfold evalConstExpr; dsimp only [versionEnv, List.lookup]
      rw [enum_none_default_calloc, proto_default_calloc]; rfl
    have he4 : evalConstExpr baseProg versionEnv mm4 str 1 (.var "default_realloc") =
        some (.fnPtr "default_realloc", .fnPtr (.ptr .void) [.ptr .void, sizeTy, .ptr .void] false, mm4, 1) := by
      unfold evalConstExpr; dsimp only [versionEnv, List.lookup]
      rw [enum_none_default_realloc, proto_default_realloc]; rfl
    have hwriteMem : writeInitVal baseProg versionEnv mm0 str 3 0 memTy
        memDefaultInit 1 = some (mm5, 1) := by
      change writeInitVal _ _ _ _ _ _ _ (.list _) _ = _
      rw [writeInitVal.eq_6 _ _ _ _ _ _ memTy _ _ "ngtcp2_mem" rfl, lookup_mem]
      obtain ⟨n, hn⟩ := baseProg_tags_ge4
      simp only [writeInitFields, nextInitMember, alignofTy, alignofAux, sizeofTy, sizeofAux, hn,
        alignUp, bind, Option.bind]
      simp only [show max 1 8 = 8 from rfl]
      simp only [writeInitVal.eq_def, CTy.stripConst,
        bind, Option.bind, Option.map]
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
    dsimp only [bind, Option.bind, Mem.sourceTU_global_mem_default, resolveDeclTy]
    rw (config := {transparency := .all}) [hwriteMem]
    rfl
  · rfl

private theorem baseProg_globals_eq :
    baseProg.globals =
      [(.static_, versionTU_global_version),
       (.static_, Mem.sourceTU_global_mem_default),
       (.static_, Pmtud.sourceTU_global_pmtud_default_probes),
       (.static_, Ksl.sourceTU_global_null_blk),
       (.static_, Conn.sourceTU_global_server_default_available_versions)] := rfl

/-! ## Core Exported Initialization Theorems -/

private theorem write_pmtud_probes_isSome (env : Env) {m : Mem} {bid : BlockId} {blk : Block}
    (hb : m.blocks bid = some blk) (hsz : blk.size = 8) (hal : blk.baseAddr.toNat % 2 = 0)
    (hperm : blk.perm = .rw) :
    (writeInitVal baseProg env m (fun _ => 12288) bid 0
      (CTy.array u16Ty (some 4))
      (Pmtud.sourceTU_global_pmtud_default_probes.init?.get (by rfl)) 1).isSome = true := by
  have hstep : ∀ (mA : Mem) (blkA : Block) (off : Nat) (v : Int),
      mA.blocks bid = some blkA → blkA.size = 8 → blkA.baseAddr.toNat % 2 = 0 → blkA.perm = .rw →
      off % 2 = 0 → off + 2 ≤ 8 →
      ∃ mB blkB, writeVal mA bid (Int64.ofInt off) u16Ty (.int .i32 (BitVec.ofInt 32 v)) = some mB ∧
        mB.blocks bid = some blkB ∧ blkB.size = 8 ∧ blkB.baseAddr.toNat % 2 = 0 ∧ blkB.perm = .rw := by
    intro mA blkA off v hbA hszA halA hpA hoff hhi
    have hoff_toInt : (Int64.ofInt (off : Int)).toInt = (off : Int) := by
      have : off = 0 ∨ off = 2 ∨ off = 4 ∨ off = 6 := by omega
      rcases this with rfl | rfl | rfl | rfl <;> rfl
    have haligned : Mem.isAligned blkA (Int64.ofInt off) 2 = true := by
      unfold Mem.isAligned
      simp [hoff_toInt, show 0 ≤ (off : Int) by omega, show (blkA.baseAddr.toNat + off) % 2 = 0 by omega]
    have hinb : Mem.inBounds blkA (Int64.ofInt off) 2 = true := by
      unfold Mem.inBounds
      simp [hoff_toInt, show 0 ≤ (off : Int) by omega, show off + 2 ≤ blkA.size by omega]
    have hwb : ∃ mB, mA.writeBytes bid (Int64.ofInt off) (Mem.encodeInt .u16 (BitVec.ofInt 16 (BitVec.ofInt 32 v).toInt)) = some mB := by
      unfold Mem.writeBytes
      split
      · rename_i hnone; rw [hbA] at hnone; cases hnone
      · rename_i blk' hsome; rw [hbA, Option.some.injEq] at hsome; subst hsome
        simp [hpA, hinb, Mem.encodeInt, IntKind.bytes, IntKind.bits]
    obtain ⟨mB, hmB⟩ := hwb
    have hwr : writeVal mA bid (Int64.ofInt off) u16Ty (.int .i32 (BitVec.ofInt 32 v)) = some mB := by
      unfold writeVal
      simp only [CTy.isConst, Bool.not_false, guard_true, hbA, CTy.unqual, CTy.intKind?,
        IntKind.align, IntKind.bytes, IntKind.bits, show (16 : Nat) / 8 = 2 from rfl, haligned,
        valAsInt?, bind, Option.bind]
      exact hmB
    have hblkB : ∃ blkB, mB.blocks bid = some blkB ∧ blkB.size = 8 ∧ blkB.baseAddr.toNat % 2 = 0 ∧ blkB.perm = .rw := by
      unfold Mem.writeBytes at hmB
      split at hmB
      · cases hmB
      · rename_i blk' hsome; rw [hbA, Option.some.injEq] at hsome; subst hsome
        simp only [hpA, hinb, Mem.encodeInt, IntKind.bytes, IntKind.bits, List.length_map,
          List.length_range, show (16 : Nat) / 8 = 2 from rfl, beq_self_eq_true, Bool.and_self,
          ↓reduceIte, Option.some.injEq] at hmB
        subst hmB
        simp only [beq_self_eq_true, ↓reduceIte]
        exact ⟨_, rfl, hszA, halA, rfl⟩
    obtain ⟨blkB, hbB, hszB, halB, hpB⟩ := hblkB
    exact ⟨mB, blkB, hwr, hbB, hszB, halB, hpB⟩
  obtain ⟨m1, blk1, hw1, hb1, hsz1, hal1, hp1⟩ := hstep m blk 0 (1454 - 48) hb hsz hal hperm (by decide) (by decide)
  obtain ⟨m2, blk2, hw2, hb2, hsz2, hal2, hp2⟩ := hstep m1 blk1 2 (1390 - 48) hb1 hsz1 hal1 hp1 (by decide) (by decide)
  obtain ⟨m3, blk3, hw3, hb3, hsz3, hal3, hp3⟩ := hstep m2 blk2 4 (1280 - 48) hb2 hsz2 hal2 hp2 (by decide) (by decide)
  obtain ⟨m4, blk4, hw4, hb4, hsz4, hal4, hp4⟩ := hstep m3 blk3 6 (1492 - 48) hb3 hsz3 hal3 hp3 (by decide) (by decide)
  change (writeInitVal _ _ _ _ _ _ _ (.list _) _).isSome = true
  rw [writeInitVal.eq_4 _ _ _ _ _ _ _ _ _ u16Ty (some 4) rfl]
  have he0 : evalConstExpr baseProg env m (fun _ => 12288) 1 (.binary .sub (.lit 1454) (.lit 48)) =
      some (.int .i32 (BitVec.ofInt 32 (1454 - 48)), .int .i32, m, 1) := rfl
  have he1 : evalConstExpr baseProg env m1 (fun _ => 12288) 1 (.binary .sub (.lit 1390) (.lit 48)) =
      some (.int .i32 (BitVec.ofInt 32 (1390 - 48)), .int .i32, m1, 1) := rfl
  have he2 : evalConstExpr baseProg env m2 (fun _ => 12288) 1 (.binary .sub (.lit 1280) (.lit 48)) =
      some (.int .i32 (BitVec.ofInt 32 (1280 - 48)), .int .i32, m2, 1) := rfl
  have he3 : evalConstExpr baseProg env m3 (fun _ => 12288) 1 (.binary .sub (.lit 1492) (.lit 48)) =
      some (.int .i32 (BitVec.ofInt 32 (1492 - 48)), .int .i32, m3, 1) := rfl
  simp only [writeInitList, sizeofTy, sizeofAux, IntKind.bytes, IntKind.bits,
    show (16 : Nat) / 8 = 2 from rfl,
    show (Int64.toInt 0 + ↑(0 : Nat) * ↑(2 : Nat) : Int) = 0 from rfl,
    show (Int64.toInt 0 + ↑(1 : Nat) * ↑(2 : Nat) : Int) = 2 from rfl,
    show (Int64.toInt 0 + ↑(2 : Nat) * ↑(2 : Nat) : Int) = 4 from rfl,
    show (Int64.toInt 0 + ↑(3 : Nat) * ↑(2 : Nat) : Int) = 6 from rfl,
    writeInitVal.eq_def, CTy.stripConst, bind, Option.bind, Option.map]
  rw [he0]; dsimp only; erw [hw1]; dsimp only
  rw [he1]; dsimp only; erw [hw2]; dsimp only
  rw [he2]; dsimp only; erw [hw3]; dsimp only
  rw [he3]; dsimp only; erw [hw4]; rfl

theorem init_exists : ∃ gb sb str eb, (initProg Ngtcp2.contractedFiles gb sb str eb).isSome := by
  refine ⟨fun _ => 4096, fun _ => 8192, fun _ => 12288, 16384, ?_⟩
  have he : (16384 : UInt64).toNat % 4 = 0 := by decide
  have hg0 : (4096 : UInt64).toNat % 8 = 0 := by decide
  have hg1 : (4096 : UInt64).toNat % 8 = 0 := by decide
  let m2 := memDefaultMem 16384 4096 4096 12288 he hg0 hg1
  have hstep3 (env : Env) : (allocVarInit baseProg env m2 (fun _ => 4096) (fun _ => 12288) 2 1
      Pmtud.sourceTU_global_pmtud_default_probes).isSome = true := by
    unfold allocVarInit
    dsimp only
    rw [pmtud_object_size, pmtud_object_align]
    have hall : allocChecked m2 8 2 .rw .global 4096 (fun _ => .byte 0) =
        some (m2.alloc 8 2 .rw .global 4096 (fun _ => .byte 0) (by decide) (by decide) (by decide)) := by
      simp [allocChecked, ptrDiffLimit]
    rw [hall]
    dsimp only [bind, Option.bind, Pmtud.sourceTU_global_pmtud_default_probes, resolveDeclTy]
    let blk3 : Block :=
      { size := 8, align := 2, perm := .rw, kind := .global, baseAddr := 4096,
        bytes := fun _ => .byte 0, sizeLt := by decide, alignPos := by decide, baseAligned := by decide }
    have hw := write_pmtud_probes_isSome env
      (m := (m2.alloc 8 2 .rw .global 4096 (fun _ => .byte 0) (by decide) (by decide) (by decide)).2)
      (bid := (m2.alloc 8 2 .rw .global 4096 (fun _ => .byte 0) (by decide) (by decide) (by decide)).1)
      (blk := blk3) (by simp [Mem.alloc, blk3]) rfl (by decide) rfl
    obtain ⟨⟨m3, ns3⟩, hm3⟩ := Option.isSome_iff_exists.mp hw
    erw [hm3]; rfl
  obtain ⟨⟨b3, ty3, m3, ns3⟩, h3⟩ := Option.isSome_iff_exists.mp (hstep3 (bindTUScope memEnv memEnv (baseProg.globalFnScope Pmtud.sourceTU_global_pmtud_default_probes.name)))
  let env3 : Env := ("pmtud_default_probes", b3, ty3) :: memEnv
  have hstep4 (env : Env) : (allocVarInit baseProg env m3 (fun _ => 4096) (fun _ => 12288) 3 ns3
      Ksl.sourceTU_global_null_blk).isSome = true := by
    unfold allocVarInit
    dsimp only
    rw [null_blk_object_size, null_blk_object_align]
    simp [allocChecked, Ksl.sourceTU_global_null_blk, ptrDiffLimit]
  obtain ⟨⟨b4, ty4, m4, ns4⟩, h4⟩ := Option.isSome_iff_exists.mp (hstep4 (bindTUScope env3 env3 (baseProg.globalFnScope Ksl.sourceTU_global_null_blk.name)))
  let env4 : Env := ("null_blk", b4, ty4) :: env3
  have hstep5 (env : Env) : (allocVarInit baseProg env m4 (fun _ => 4096) (fun _ => 12288) 4 ns4
      Conn.sourceTU_global_server_default_available_versions).isSome = true := by
    unfold allocVarInit
    dsimp only
    rw [avail_object_size, avail_object_align]
    have hall : allocChecked m4 4 1 .rw .global 4096 (fun _ => .byte 0) =
        some (m4.alloc 4 1 .rw .global 4096 (fun _ => .byte 0) (by decide) (by decide) (by decide)) := by
      simp [allocChecked, ptrDiffLimit]
    rw [hall]
    dsimp only [bind, Option.bind, Conn.sourceTU_global_server_default_available_versions, resolveDeclTy]
    unfold writeInitVal
    dsimp only [CTy.unqual, CTy.arrayLeafIntKind?]
    have hbytesLen : (Conn.sourceTU_vals_server_default_available_versions.toList.flatMap
        fun v => Mem.encodeInt .u8 (BitVec.ofInt IntKind.u8.bits v)).length = 4 := by decide
    have hwb : ((m4.alloc 4 1 .rw .global 4096 (fun _ => .byte 0) (by decide) (by decide) (by decide)).2.writeBytes
        (m4.alloc 4 1 .rw .global 4096 (fun _ => .byte 0) (by decide) (by decide) (by decide)).1 0
        (Conn.sourceTU_vals_server_default_available_versions.toList.flatMap
          fun v => Mem.encodeInt .u8 (BitVec.ofInt IntKind.u8.bits v))).isSome = true := by
      unfold Mem.writeBytes
      split
      · rename_i hnone; simp [Mem.alloc] at hnone
      · rename_i blk hsome; simp [Mem.alloc] at hsome; subst hsome
        simp [Mem.inBounds, hbytesLen, show (0 : Int64).toInt = 0 from rfl]
    obtain ⟨m5, hm5⟩ := Option.isSome_iff_exists.mp hwb
    rw [hm5]; rfl
  obtain ⟨⟨b5, ty5, m5, ns5⟩, h5⟩ := Option.isSome_iff_exists.mp (hstep5 (bindTUScope env4 env4 (baseProg.globalFnScope Conn.sourceTU_global_server_default_available_versions.name)))
  have hglobs : initProg.initGlobs (fun _ => 4096) (fun _ => 12288) baseProg 0 0
      [("errno", 0, .int .i32)] (errnoMem 16384 he) baseProg.globals =
      some (("server_default_available_versions", b5, ty5) :: env4, m5, ns5) := by
    rw [baseProg_globals_eq]
    rw [initProg.initGlobs.eq_2]
    have hsk1 : (([("errno", 0, .int .i32)] : Env).lookup versionTU_global_version.name).isSome = false := rfl
    simp only [hsk1, Bool.false_eq_true, ↓reduceIte, bind, Option.bind]
    rw [alloc_version_eq (fun _ => 4096) (fun _ => 12288) 16384 he]
    simp only [hg0, ↓reduceDIte]
    rw [initProg.initGlobs.eq_2]
    have hsk2 : (versionEnv.lookup Mem.sourceTU_global_mem_default.name).isSome = false := rfl
    simp only [versionTU_global_version, hsk2, Bool.false_eq_true, ↓reduceIte, bind, Option.bind]
    rw [alloc_mem_default_eq (fun _ => 4096) (fun _ => 12288) 16384 he hg0]
    simp only [hg1, ↓reduceDIte]
    rw [initProg.initGlobs.eq_2]
    have hsk3 : (memEnv.lookup Pmtud.sourceTU_global_pmtud_default_probes.name).isSome = false := rfl
    simp only [Mem.sourceTU_global_mem_default, hsk3, Bool.false_eq_true, ↓reduceIte, bind, Option.bind]
    rw [h3]; dsimp only
    rw [initProg.initGlobs.eq_2]
    have hsk4 : (env3.lookup Ksl.sourceTU_global_null_blk.name).isSome = false := rfl
    change (if (env3.lookup Ksl.sourceTU_global_null_blk.name).isSome = true then _ else _) = _
    rw [hsk4]; simp only [Bool.false_eq_true, ↓reduceIte, bind, Option.bind]
    erw [h4]; dsimp only
    rw [initProg.initGlobs.eq_2]
    have hsk5 : (env4.lookup Conn.sourceTU_global_server_default_available_versions.name).isSome = false := rfl
    change (if (env4.lookup Conn.sourceTU_global_server_default_available_versions.name).isSome = true then _ else _) = _
    rw [hsk5]; simp only [Bool.false_eq_true, ↓reduceIte, bind, Option.bind]
    erw [h5]; rfl
  unfold initProg
  rw [linkedFiles_eq, Linkage.prog_checked]
  change (allocChecked Mem.empty 4 4 .rw .global 16384 (fun _ => .byte 0) >>= _).isSome = true
  have herrno : allocChecked Mem.empty 4 4 .rw .global 16384 (fun _ => .byte 0) =
      some (0, errnoMem 16384 he) := by
    simp [allocChecked, ptrDiffLimit, errnoMem, Mem.alloc, Mem.empty]
  rw [herrno]
  dsimp only [bind, Option.bind]
  change (initProg.initGlobs (fun _ => 4096) (fun _ => 12288) baseProg 0 0
      [("errno", 0, .int .i32)] (errnoMem 16384 he) baseProg.globals >>= _).isSome = true
  rw [hglobs]
  dsimp only [bind, Option.bind]
  have hstat_eq := initStatics_all_empty (fun _ => 8192) (fun _ => 12288) baseProg
    (("server_default_available_versions", b5, ty5) :: env4) 0 ns5 m5 []
    linkedFnDefs
    all_contracted_noStatic
  erw [hstat_eq]
  rfl

theorem init_prog_fields {gb sb str eb prog env m0 os0}
    (hi : initProg Ngtcp2.contractedFiles gb sb str eb = some (prog, env, m0, os0)) :
    prog.tags = baseProg.tags ∧
    prog.fns = baseProg.fns ∧
    prog.fnProtos = baseProg.fnProtos ∧
    prog.globalEnv = env ∧
    os0.errnoBlk = 0 ∧
    (∀ k, prog.fnStatics k = baseProg.fnStatics k) := by
  unfold initProg at hi
  rw [linkedFiles_eq, Linkage.prog_checked] at hi
  simp only [bind, Option.bind] at hi
  cases herrno : allocChecked Mem.empty 4 4 .rw .global eb (fun _ => .byte 0) with
  | none => simp [herrno] at hi
  | some p0 =>
    rcases p0 with ⟨eBid, mE⟩
    have heBid : eBid = 0 := allocChecked_bid_eq_nextBlock herrno
    subst heBid
    simp only [herrno] at hi
    cases hglobs : initProg.initGlobs gb str baseProg 0 0 [("errno", 0, .int .i32)] mE baseProg.globals with
    | none => simp [hglobs] at hi
    | some g =>
      rcases g with ⟨gEnv, m1, ns1⟩
      simp only [hglobs] at hi
      have hstat_eq := initStatics_all_empty sb str baseProg gEnv 0 ns1 m1 []
        linkedFnDefs
        all_contracted_noStatic
      erw [hstat_eq] at hi
      simp only [pure, Pure.pure, Option.some.injEq, Prod.mk.injEq] at hi
      obtain ⟨rfl, rfl, rfl, rfl⟩ := hi
      refine ⟨rfl, rfl, rfl, rfl, rfl, ?_⟩
      intro k
      change ((linkedFnDefs.foldl (fun acc f => (f.name, []) :: acc) []).lookup k).getD [] ++
          bindTUScope gEnv [] (baseProg.fnStatics k) = baseProg.fnStatics k
      have functions : functionAliasesOnly (baseProg.fnStatics k) = true :=
        fnStatics_of_scopes (files := Ngtcp2.contractedFiles) (scopes := some Linkage.scopes)
          (P := fun e => functionAliasesOnly e = true) rfl
          (List.all_eq_true.mp (show Linkage.scopes.all (fun p => functionAliasesOnly p.2) = true from rfl)) k
      rw [initStatics_lookup_getD_nil all_contracted_noStatic (fun _ h => by cases h) hstat_eq, List.nil_append,
        bindTUScope_functions functions, List.append_nil]

private theorem init_first_two_globals {gb sb str eb prog env m0 os0}
    (hi : initProg Ngtcp2.contractedFiles gb sb str eb = some (prog, env, m0, os0)) :
    ∃ (he : eb.toNat % 4 = 0) (hg0 : (gb 0).toNat % 8 = 0) (hg1 : (gb 1).toNat % 8 = 0) (nsTail : Nat),
      initProg.initGlobs gb str baseProg 2 1 memEnv (memDefaultMem eb (gb 0) (gb 1) (str 0) he hg0 hg1)
        [(.static_, Pmtud.sourceTU_global_pmtud_default_probes),
         (.static_, Ksl.sourceTU_global_null_blk),
         (.static_, Conn.sourceTU_global_server_default_available_versions)] = some (env, m0, nsTail) := by
  unfold initProg at hi
  rw [linkedFiles_eq, Linkage.prog_checked] at hi
  simp only [bind, Option.bind] at hi
  have herrno_eq : allocChecked Mem.empty 4 4 .rw .global eb (fun _ => .byte 0) =
      if h : eb.toNat % 4 = 0 then some (0, errnoMem eb h) else none := by
    unfold allocChecked; simp [ptrDiffLimit, errnoMem, Mem.alloc, Mem.empty]
  rw [herrno_eq] at hi
  by_cases he : eb.toNat % 4 = 0
  · simp only [he, ↓reduceDIte] at hi
    cases hglobs : initProg.initGlobs gb str baseProg 0 0 [("errno", 0, .int .i32)] (errnoMem eb he) baseProg.globals with
    | none => simp [hglobs] at hi
    | some g =>
      rcases g with ⟨gEnv, m1, ns1⟩
      simp only [hglobs] at hi
      have hstat_eq := initStatics_all_empty sb str baseProg gEnv 0 ns1 m1 []
        linkedFnDefs
        all_contracted_noStatic
      erw [hstat_eq] at hi
      simp only [pure, Pure.pure, Option.some.injEq, Prod.mk.injEq] at hi
      obtain ⟨_, rfl, rfl, _⟩ := hi
      rw [baseProg_globals_eq] at hglobs
      rw [initProg.initGlobs.eq_2] at hglobs
      have hsk1 : (([("errno", 0, .int .i32)] : Env).lookup versionTU_global_version.name).isSome = false := rfl
      simp only [hsk1, Bool.false_eq_true, ↓reduceIte, bind, Option.bind] at hglobs
      rw [alloc_version_eq gb str eb he] at hglobs
      by_cases hg0 : (gb 0).toNat % 8 = 0
      · simp only [hg0, ↓reduceDIte] at hglobs
        rw [initProg.initGlobs.eq_2] at hglobs
        have hsk2 : (versionEnv.lookup Mem.sourceTU_global_mem_default.name).isSome = false := rfl
        simp only [versionTU_global_version, hsk2, Bool.false_eq_true, ↓reduceIte, bind, Option.bind] at hglobs
        rw [alloc_mem_default_eq gb str eb he hg0] at hglobs
        by_cases hg1 : (gb 1).toNat % 8 = 0
        · simp only [hg1, ↓reduceDIte, Mem.sourceTU_global_mem_default] at hglobs
          exact ⟨he, hg0, hg1, ns1, hglobs⟩
        · simp [hg1] at hglobs
      · simp [hg0] at hglobs
  · simp [he] at hi

theorem init_version_facts {gb sb str eb prog env m0 os0}
    (hi : initProg Ngtcp2.contractedFiles gb sb str eb = some (prog, env, m0, os0)) :
    prog.fns "ngtcp2_version" = some versionTU_fn_ngtcp2_version ∧
    prog.fnProtos "ngtcp2_version" = some (versionTU_fn_ngtcp2_version.retTy, [.int .i32], false) ∧
    (prog.fnStatics "ngtcp2_version" ++ prog.globalEnv).lookup "version" = some (1, versionTy) ∧
    ∀ m, GlobalsKept os0.errnoBlk m0 m → VersionInfo prog.tags m (.ptr 1 0) := by
  obtain ⟨htags, hfns, hprotos, hgenv, herr, hstat⟩ := init_prog_fields hi
  obtain ⟨he, hg0, hg1, nsTail, htail⟩ := init_first_two_globals hi
  let mPre := memDefaultMem eb (gb 0) (gb 1) (str 0) he hg0 hg1
  have hfn : baseProg.fns "ngtcp2_version" = some versionTU_fn_ngtcp2_version :=
    lookup_fns_of_prefix (tus := [Version.versionABI]) (tu := Version.versionTU) rfl
      (by intro t ht; simp at ht; subst ht; rfl) rfl
  have hpr : baseProg.fnProtos "ngtcp2_version" = some (versionTU_fn_ngtcp2_version.retTy, [.int .i32], false) :=
    lookup_protos_of_prefix (tus := [Version.versionABI]) (tu := Version.versionTU) rfl
      (by intro t ht; simp at ht; subst ht; rfl) rfl
  have hlook : env.lookup "version" = some (1, versionTy) :=
    initGlobs_preserves_lookup (by rfl : memEnv.lookup "version" = some (1, versionTy)) htail
  have hb1_m0 : m0.blocks 1 = mPre.blocks 1 :=
    initGlobs_preserves_block (b := 1) (blk := (mPre.blocks 1).get (by rfl)) (by rfl) htail
  have hb2_m0 : m0.blocks 2 = mPre.blocks 2 :=
    initGlobs_preserves_block (b := 2) (blk := (mPre.blocks 2).get (by rfl)) (by rfl) htail
  have hscope : baseProg.fnStatics "ngtcp2_version" = [] := by
    rfl
  refine ⟨by rw [hfns]; exact hfn, by rw [hprotos]; exact hpr, by rw [hstat, hscope, List.nil_append, hgenv]; exact hlook, ?_⟩
  intro m kept
  rw [htags]
  have hb : m.blocks 1 = mPre.blocks 1 := kept 1 _ hb1_m0 (by rw [herr]; decide) rfl
  have hs : m.blocks 2 = mPre.blocks 2 := kept 2 _ hb2_m0 (by rw [herr]; decide) rfl
  obtain ⟨n, hn⟩ := baseProg_tags_ge4
  have layoutAge : fieldLayout? baseProg.tags (.structTy "ngtcp2_info") "age" = some (0, .int .i32) := by
    simp [fieldLayout?, CTy.unqual, lookup_info, findStructField, infoFields, memberBit, CTy.bitWidth?,
      alignofTy, alignofAux, hn, alignUp, IntKind.align, IntKind.bytes, IntKind.bits]
  have layoutNum : fieldLayout? baseProg.tags (.structTy "ngtcp2_info") "version_num" = some (4, .int .i32) := by
    simp [fieldLayout?, CTy.unqual, lookup_info, findStructField, infoFields, memberBit, CTy.bitWidth?,
      alignofTy, alignofAux, sizeofTy, sizeofAux, hn, alignUp, IntKind.align, IntKind.bytes, IntKind.bits]
  have layoutStr : fieldLayout? baseProg.tags (.structTy "ngtcp2_info") "version_str" = some (8, .ptr (.const_ (.int .i8))) := by
    simp [fieldLayout?, CTy.unqual, lookup_info, findStructField, infoFields, memberBit, CTy.bitWidth?,
      alignofTy, alignofAux, sizeofTy, sizeofAux, hn, alignUp, IntKind.align, IntKind.bytes, IntKind.bits]
  unfold VersionInfo
  simp only [readField?, layoutAge, layoutNum, layoutStr, bind, Option.bind]
  refine ⟨?_, ?_, 2, ?_, ?_⟩
  · unfold readVal
    simp only [CTy.unqual, CTy.intKind?, bind, Option.bind, Mem.readBytes, hb]
    change ((guard (decide ((gb 0).toNat % 4 == 0)) : Option Unit) >>= _) = _
    simp [show (gb 0).toNat % 4 = 0 by omega] <;> rfl
  · unfold readVal
    simp only [CTy.unqual, CTy.intKind?, bind, Option.bind, Mem.readBytes, hb]
    change ((guard (decide (((gb 0).toNat + 4) % 4 == 0)) : Option Unit) >>= _) = _
    simp [show ((gb 0).toNat + 4) % 4 = 0 by omega] <;> rfl
  · unfold readVal
    simp only [CTy.unqual, bind, Option.bind, Mem.readBytes, hb]
    change ((guard (decide (((gb 0).toNat + 8) % 8 == 0)) : Option Unit) >>= _) = _
    simp [show ((gb 0).toNat + 8) % 8 = 0 by omega] <;> rfl
  · unfold Mem.readBytes; rw [hs]; rfl

theorem init_mem_default_facts {gb sb str eb prog env m0 os0}
    (hi : initProg Ngtcp2.contractedFiles gb sb str eb = some (prog, env, m0, os0)) :
    prog.fns "ngtcp2_mem_default" = some Mem.sourceTU_fn_ngtcp2_mem_default ∧
    prog.fnProtos "ngtcp2_mem_default" = some (Mem.sourceTU_fn_ngtcp2_mem_default.retTy, [], false) ∧
    (prog.fnStatics "ngtcp2_mem_default" ++ prog.globalEnv).lookup "mem_default" = some (3, memTy) ∧
    ∀ m, GlobalsKept os0.errnoBlk m0 m → DefaultMemInfo prog.tags m (.ptr 3 0) := by
  obtain ⟨htags, hfns, hprotos, hgenv, herr, hstat⟩ := init_prog_fields hi
  obtain ⟨he, hg0, hg1, nsTail, htail⟩ := init_first_two_globals hi
  let mPre := memDefaultMem eb (gb 0) (gb 1) (str 0) he hg0 hg1
  have hfn : baseProg.fns "ngtcp2_mem_default" = some Mem.sourceTU_fn_ngtcp2_mem_default :=
    lookup_fns_of_prefix
      (tus := [Version.versionABI, Version.versionTU, Err.sourceTU]) (tu := Mem.sourceTU) rfl
      (by intro t ht; simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
          rcases ht with rfl | rfl | rfl <;> rfl) rfl
  have hpr : baseProg.fnProtos "ngtcp2_mem_default" = some (Mem.sourceTU_fn_ngtcp2_mem_default.retTy, [], false) :=
    lookup_protos_of_prefix
      (tus := [Version.versionABI, Version.versionTU, Err.sourceTU]) (tu := Mem.sourceTU) rfl
      (by intro t ht; simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
          rcases ht with rfl | rfl | rfl <;> rfl) rfl
  have hlook : env.lookup "mem_default" = some (3, memTy) :=
    initGlobs_preserves_lookup (by rfl : memEnv.lookup "mem_default" = some (3, memTy)) htail
  have hb3_m0 : m0.blocks 3 = mPre.blocks 3 :=
    initGlobs_preserves_block (b := 3) (blk := (mPre.blocks 3).get (by rfl)) (by rfl) htail
  have hscope : baseProg.fnStatics "ngtcp2_mem_default" = [] := by
    rfl
  refine ⟨by rw [hfns]; exact hfn, by rw [hprotos]; exact hpr, by rw [hstat, hscope, List.nil_append, hgenv]; exact hlook, ?_⟩
  intro m kept
  rw [htags]
  have hb : m.blocks 3 = mPre.blocks 3 := kept 3 _ hb3_m0 (by rw [herr]; decide) rfl
  obtain ⟨n, hn⟩ := baseProg_tags_ge4
  have l0 : fieldLayout? baseProg.tags (.structTy "ngtcp2_mem") "user_data" = some (0, .ptr .void) := by
    simp [fieldLayout?, CTy.unqual, lookup_mem, findStructField, memFields, memberBit, CTy.bitWidth?,
      alignofTy, alignofAux, hn, alignUp]
  have l1 : fieldLayout? baseProg.tags (.structTy "ngtcp2_mem") "malloc" =
      some (8, .typedef "ngtcp2_malloc" (.fnPtr (.ptr .void) [sizeTy, .ptr .void] false)) := by
    simp [fieldLayout?, CTy.unqual, lookup_mem, findStructField, memFields, memberBit, CTy.bitWidth?,
      alignofTy, alignofAux, sizeofTy, sizeofAux, hn, alignUp]
  have l2 : fieldLayout? baseProg.tags (.structTy "ngtcp2_mem") "free" =
      some (16, .typedef "ngtcp2_free" (.fnPtr .void [.ptr .void, .ptr .void] false)) := by
    simp [fieldLayout?, CTy.unqual, lookup_mem, findStructField, memFields, memberBit, CTy.bitWidth?,
      alignofTy, alignofAux, sizeofTy, sizeofAux, hn, alignUp]
  have l3 : fieldLayout? baseProg.tags (.structTy "ngtcp2_mem") "calloc" =
      some (24, .typedef "ngtcp2_calloc" (.fnPtr (.ptr .void) [sizeTy, sizeTy, .ptr .void] false)) := by
    simp [fieldLayout?, CTy.unqual, lookup_mem, findStructField, memFields, memberBit, CTy.bitWidth?,
      alignofTy, alignofAux, sizeofTy, sizeofAux, hn, alignUp]
  have l4 : fieldLayout? baseProg.tags (.structTy "ngtcp2_mem") "realloc" =
      some (32, .typedef "ngtcp2_realloc" (.fnPtr (.ptr .void) [.ptr .void, sizeTy, .ptr .void] false)) := by
    simp [fieldLayout?, CTy.unqual, lookup_mem, findStructField, memFields, memberBit, CTy.bitWidth?,
      alignofTy, alignofAux, sizeofTy, sizeofAux, hn, alignUp]
  unfold DefaultMemInfo
  simp only [readField?, l0, l1, l2, l3, l4, bind, Option.bind]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold readVal; simp only [CTy.unqual, bind, Option.bind, Mem.readBytes, hb]
    change ((guard (decide ((gb 1).toNat % 8 == 0)) : Option Unit) >>= _) = _
    simp [show (gb 1).toNat % 8 = 0 by omega] <;> rfl
  · unfold readVal; simp only [CTy.unqual, bind, Option.bind, Mem.readBytes, hb]
    change ((guard (decide (((gb 1).toNat + 8) % 8 == 0)) : Option Unit) >>= _) = _
    simp [show ((gb 1).toNat + 8) % 8 = 0 by omega] <;> rfl
  · unfold readVal; simp only [CTy.unqual, bind, Option.bind, Mem.readBytes, hb]
    change ((guard (decide (((gb 1).toNat + 16) % 8 == 0)) : Option Unit) >>= _) = _
    simp [show ((gb 1).toNat + 16) % 8 = 0 by omega] <;> rfl
  · unfold readVal; simp only [CTy.unqual, bind, Option.bind, Mem.readBytes, hb]
    change ((guard (decide (((gb 1).toNat + 24) % 8 == 0)) : Option Unit) >>= _) = _
    simp [show ((gb 1).toNat + 24) % 8 = 0 by omega] <;> rfl
  · unfold readVal; simp only [CTy.unqual, bind, Option.bind, Mem.readBytes, hb]
    change ((guard (decide (((gb 1).toNat + 32) % 8 == 0)) : Option Unit) >>= _) = _
    simp [show ((gb 1).toNat + 32) % 8 = 0 by omega] <;> rfl

end Ngtcp2.Proof

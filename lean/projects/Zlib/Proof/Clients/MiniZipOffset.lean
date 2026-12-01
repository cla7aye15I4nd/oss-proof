import Zlib.Proof.Clients.Contrib
import Zlib.Code.contrib.minizip.«unzip.c»
import VCGen.AutoCore
import VCGen.Call
import VCGen.StructAt
import Zlib.Proof.Core.SymHeapBridge
open C99 Machine C99.Sem C99.Spec C99.Proof VCGen VCGen.Call Zlib.MiniZip.unzip
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
namespace Zlib.Proof.Clients.MiniZipOffset

def tags := collectTagEnv sourceTU.items
def unzTy : CTy := match tags.lookup "unz64_s" with
  | some (.structDef fields) => .anonStruct fields
  | _ => .void

def zposTy : CTy := .typedef "ZPOS64_T" (.typedef "ui64_t" (.int .u64))
def schema : StructSchema where
  ty := unzTy
  size := 368
  align := 8
  fields := [
    ⟨"gi", 104, .typedef "unz_global_info64" (.structTy "unz_global_info64_s"), 16, 8⟩,
    ⟨"num_file", 128, zposTy, 8, 8⟩,
    ⟨"pos_in_central_dir", 136, zposTy, 8, 8⟩,
    ⟨"current_file_ok", 144, zposTy, 8, 8⟩]

theorem schemaOK : StructLayoutOK tags schema where
  sizeEq := by cbv
  alignEq := by cbv
  alignPos := by decide
  namesNodup := nodup_of_fieldsAllDistinct (by decide)
  disjointSorted := by decide
  arithOK := by decide
  fieldLayoutSome := by
    intro f hf
    simp only [schema, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl <;> cbv
  fieldSizesAligns := by
    intro f hf
    simp only [schema, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl <;> cbv
def giSchema : StructSchema where
  ty := .structTy "unz_global_info64_s"
  size := 16
  align := 8
  fields := [⟨"number_entry", 0, zposTy, 8, 8⟩]
theorem giSchemaOK : StructLayoutOK tags giSchema where
  sizeEq := by cbv
  alignEq := by cbv
  alignPos := by decide
  namesNodup := nodup_of_fieldsAllDistinct (by decide)
  disjointSorted := by decide
  arithOK := by decide
  fieldLayoutSome := by
    intro f hf
    simp only [giSchema, List.mem_cons, List.not_mem_nil, or_false] at hf
    subst f
    cbv
  fieldSizesAligns := by
    intro f hf
    simp only [giSchema, List.mem_cons, List.not_mem_nil, or_false] at hf
    subst f
    cbv

def vals (n pos ok : BitVec IntKind.u64.bits) : FieldVals :=
  ((FieldVals.empty.set "num_file" (.int .u64 n)).set "pos_in_central_dir" (.int .u64 pos)).set "current_file_ok" (.int .u64 ok)
def giVals (n : BitVec IntKind.u64.bits) : FieldVals := FieldVals.empty.set "number_entry" (.int .u64 n)

variable (cfg : PointerConfig) (ext : ExtHandler)
abbrev noSpecs (prog : Prog) : SpecEnv prog cfg ext := SpecEnv.empty prog cfg ext

theorem getOffset_vc (prog : Prog) (b : BlockId) (n pos ok count : BitVec IntKind.u64.bits)
    :
    vcFn prog cfg (noSpecs cfg ext prog) sourceTU_fn_unzGetOffset64
      (annotateCStmt {} sourceTU_fn_unzGetOffset64.body)
      (fun m _ args => args = [.ptr b 0] ∧ StructAt prog.tags m b 0 schema false (vals n pos ok) ∧ StructAt prog.tags m b 104 giSchema false (giVals count))
      (fun m os _ rv m' os' => Zlib.Proof.MemBlocksUnchanged m m' ∧ os' = os ∧ rv = .int .u64 (if ok = 0 ∨ (count ≠ 0 ∧ count ≠ 65535 ∧ n = count) then 0 else pos)) := by
  intro m os args hvt hlen hp
  simp only [Zlib.Proof.MemBlocksUnchanged]
  obtain ⟨rfl, hs, hgi⟩ := hp
  simp only [sourceTU_fn_unzGetOffset64] at hlen hvt
  dsimp only [sourceTU_fn_unzGetOffset64, annotateCStmt, annotateCStmtAux, annotateCStmtListAux,
    fnEntryState, fnEntryPost, List.length_cons, List.length_nil, List.take_succ_cons,
    List.take_zero, List.zip, List.zipWith, List.reverse, List.reverseAux, List.map]
  simp only [List.contains_nil, Bool.false_eq_true, ↓reduceIte]
  vc_unfold
  vc_unfold
  vc_unfold
  vc_unfold
  vc_unfold
  simp only [sizeofTy_ptr, alignofTy_ptr, ptrDiffLimit_val]
  refine ⟨by decide, by decide, ?_⟩
  vc_unfold
  constructor
  · intro h; exact (h rfl).elim
  · intro _
    constructor
    · exact Or.inr ⟨_, _, rfl⟩
    · vc_unfold
      intro off' hoff
      subst off'
      vc_unfold
      have hfield : fieldLayout? prog.tags unzTy "current_file_ok" = some (144, zposTy) := by
        exact hs.layoutOK.fieldLayoutSome ⟨"current_file_ok", 144, zposTy, 8, 8⟩ (by simp [schema])
      rw [← fieldLayout?_unqual]
      simp only [CTy.unqual]
      conv at hfield => lhs; arg 2; cbv
      rw [hfield]
      simp only
      have hr := hs.fields ⟨"current_file_ok", 144, zposTy, 8, 8⟩ (.int .u64 ok)
        (by simp [schema]) (by simp [vals, FieldVals.set])
      obtain ⟨blk, hb, _, _, _⟩ := hs.cell
      simp only [zposTy, CTy.unqual] at hr ⊢
      simp only [true_and]
      refine ⟨⟨blk, hb⟩, ?_⟩
      rw [hr]
      vc_unfold
      by_cases hok : ok = 0
      · subst ok
        simp
        intro h; cases h
      · have hbeq : (ok == 0) = false := beq_false_of_ne hok
        simp
        vc_unfold
        constructor
        · intro h; exact (hok h).elim
        · intro _
          vc_unfold
          have hgiField : fieldLayout? prog.tags unzTy "gi" = some (104, .typedef "unz_global_info64" (.structTy "unz_global_info64_s")) := by exact hs.layoutOK.fieldLayoutSome ⟨"gi", 104, .typedef "unz_global_info64" (.structTy "unz_global_info64_s"), 16, 8⟩ (by simp [schema])
          conv at hgiField => lhs; arg 2; cbv
          rw [← fieldLayout?_unqual]
          simp only [CTy.unqual]
          rw [hgiField]
          simp only
          have hnum : fieldLayout? prog.tags (.typedef "unz_global_info64" (.structTy "unz_global_info64_s")) "number_entry" = some (0, zposTy) := by exact hgi.layoutOK.fieldLayoutSome ⟨"number_entry", 0, zposTy, 8, 8⟩ (by simp [giSchema])
          rw [hnum]
          simp only
          vc_unfold
          have hrgi := hgi.fields ⟨"number_entry", 0, zposTy, 8, 8⟩ (.int .u64 count)
            (by simp [giSchema]) (by simp [giVals, FieldVals.set])
          simp only [zposTy, CTy.unqual] at hrgi ⊢
          simp only [true_and]
          refine ⟨⟨blk, hb⟩, ?_⟩
          have hoff : Int64.ofInt ((Int64.toInt 0 + ((104 : Nat) : Int)).bmod Int64.size) + Int64.ofInt ((0 : Nat) : Int) = Int64.ofInt (Int64.toInt 104 + ((0 : Nat) : Int)) := by decide
          rw [hoff, hrgi]
          vc_unfold
          by_cases hc : count = 0
          · subst count
            simp
            have hpos : fieldLayout? prog.tags unzTy "pos_in_central_dir" = some (136, zposTy) := by exact hs.layoutOK.fieldLayoutSome ⟨"pos_in_central_dir", 136, zposTy, 8, 8⟩ (by simp [schema])
            conv at hpos => lhs; arg 2; cbv
            rw [← fieldLayout?_unqual]
            simp only [CTy.unqual]
            rw [hpos]
            simp only [zposTy, CTy.unqual]
            have hrpos := hs.fields ⟨"pos_in_central_dir", 136, zposTy, 8, 8⟩ (.int .u64 pos)
              (by simp [schema]) (by simp [vals, FieldVals.set])
            simp only [true_and]
            refine ⟨⟨blk, hb⟩, ?_⟩
            change readVal prog.tags m b (Int64.ofInt ((136 : Nat) : Int)) (.typedef "ZPOS64_T" (.typedef "ui64_t" (.int .u64))) = some (.int .u64 pos) at hrpos
            rw [hrpos]
            vc_unfold
            simp
            intro h; exact (hok h).elim
          · simp
            have hcn : count.toNat ≠ 0 := fun h => hc (BitVec.eq_of_toNat_eq h)
            refine ⟨?_, ?_⟩
            · intro _ _
              refine ⟨⟨blk, hb⟩, ?_⟩
              have hg : readVal prog.tags m b 104 (.typedef "ZPOS64_T" (.typedef "ui64_t" (.int .u64))) = some (.int .u64 count) := by simpa using hrgi
              rw [hg]
              vc_unfold
              have hconst : max ((65535#IntKind.i32.bits).toInt % 2 ^ IntKind.u64.bits) 0 = (65535 : Int) := by decide
              have hnconst : (65535 : BitVec IntKind.u64.bits).toNat = 65535 := by decide
              by_cases hx : count = 65535
              · subst count
                have hrem : 65535 % 2 ^ IntKind.u64.bits = 65535 := by decide
                simp [hconst, hrem]
                have hpos : fieldLayout? prog.tags unzTy "pos_in_central_dir" = some (136, zposTy) := by exact hs.layoutOK.fieldLayoutSome ⟨"pos_in_central_dir", 136, zposTy, 8, 8⟩ (by simp [schema])
                conv at hpos => lhs; arg 2; cbv
                rw [← fieldLayout?_unqual]
                simp only [CTy.unqual]
                rw [hpos]
                simp only [zposTy, CTy.unqual]
                have hrpos := hs.fields ⟨"pos_in_central_dir", 136, zposTy, 8, 8⟩ (.int .u64 pos)
                  (by simp [schema]) (by simp [vals, FieldVals.set])
                simp only [true_and]
                refine ⟨⟨blk, hb⟩, ?_⟩
                change readVal prog.tags m b (Int64.ofInt ((136 : Nat) : Int)) (.typedef "ZPOS64_T" (.typedef "ui64_t" (.int .u64))) = some (.int .u64 pos) at hrpos
                rw [hrpos]
                vc_unfold
                simp
                intro h; exact (hok h).elim
              · have hxnat : count.toNat ≠ 65535 := by
                  intro h
                  apply hx
                  apply BitVec.eq_of_toNat_eq
                  simpa only [hnconst] using h
                have hxint : (count.toNat : Int) ≠ 65535 := by intro h; apply hxnat; omega
                simp [hconst]
                constructor
                · intro _ _
                  vc_unfold
                  simp only [show IntKind.i32.bits ≠ 0 by decide, true_implies, false_implies, and_true, not_false_eq_true]
                  have hnfield : fieldLayout? prog.tags unzTy "num_file" = some (128, zposTy) := by exact hs.layoutOK.fieldLayoutSome ⟨"num_file", 128, zposTy, 8, 8⟩ (by simp [schema])
                  conv at hnfield => lhs; arg 2; cbv
                  rw [← fieldLayout?_unqual]
                  simp only [CTy.unqual]
                  rw [hnfield]
                  simp only [zposTy, CTy.unqual, true_and]
                  refine ⟨⟨blk, hb⟩, ?_⟩
                  have hrn := hs.fields ⟨"num_file", 128, zposTy, 8, 8⟩ (.int .u64 n)
                    (by simp [schema]) (by simp [vals, FieldVals.set])
                  change readVal prog.tags m b (Int64.ofInt ((128 : Nat) : Int)) (.typedef "ZPOS64_T" (.typedef "ui64_t" (.int .u64))) = some (.int .u64 n) at hrn
                  rw [hrn]
                  vc_unfold
                  rw [← fieldLayout?_unqual]
                  simp only [CTy.unqual]
                  rw [hgiField]
                  simp only
                  rw [hnum]
                  simp only [zposTy, CTy.unqual, true_and]
                  refine ⟨⟨blk, hb⟩, ?_⟩
                  have hoff2 : Int64.ofInt (((104 : Nat) : Int).bmod Int64.size) + Int64.ofInt ((0 : Nat) : Int) = Int64.ofInt (Int64.toInt 104 + ((0 : Nat) : Int)) := by decide
                  rw [hoff2, hrgi]
                  vc_unfold
                  by_cases heq : n = count
                  · subst n
                    simp
                    constructor
                    · intro _ _ h; exact (hx (h hc)).elim
                    · intro h; cases h
                  · have hnat : n.toNat ≠ count.toNat := fun h => heq (BitVec.eq_of_toNat_eq h)
                    have hnatInt : (n.toNat : Int) ≠ (count.toNat : Int) := by intro h; apply hnat; omega
                    simp [heq]
                    constructor
                    · intro h; exact (hnatInt h).elim
                    · intro _
                      have hpos : fieldLayout? prog.tags unzTy "pos_in_central_dir" = some (136, zposTy) := by exact hs.layoutOK.fieldLayoutSome ⟨"pos_in_central_dir", 136, zposTy, 8, 8⟩ (by simp [schema])
                      conv at hpos => lhs; arg 2; cbv
                      rw [← fieldLayout?_unqual]
                      simp only [CTy.unqual]
                      rw [hpos]
                      simp only [zposTy, CTy.unqual, true_and]
                      refine ⟨⟨blk, hb⟩, ?_⟩
                      have hrpos := hs.fields ⟨"pos_in_central_dir", 136, zposTy, 8, 8⟩ (.int .u64 pos)
                        (by simp [schema]) (by simp [vals, FieldVals.set])
                      change readVal prog.tags m b (Int64.ofInt ((136 : Nat) : Int)) (.typedef "ZPOS64_T" (.typedef "ui64_t" (.int .u64))) = some (.int .u64 pos) at hrpos
                      rw [hrpos]
                      vc_unfold
                      simp
                      intro h; exact (hok h).elim
                · intro h
                  exact False.elim ((by decide : IntKind.i32.bits ≠ 0) (h hxint))
            · intro h
              exact False.elim ((by decide : IntKind.i32.bits ≠ 0) (h hcn))

theorem getOffset_callEntry {prog : Prog} {m : Mem} {os : OSState} {b : BlockId}
    {n pos ok count : BitVec IntKind.u64.bits}
    (hfn : prog.fns "unzGetOffset64" = some sourceTU_fn_unzGetOffset64)
    (hs : StructAt prog.tags m b 0 schema false (vals n pos ok))
    (hgi : StructAt prog.tags m b 104 giSchema false (giVals count)) :
    WPTerm prog cfg ext
      (fun rv _ _ => rv = .int .u64 (if ok = 0 ∨ (count ≠ 0 ∧ count ≠ 65535 ∧ n = count) then 0 else pos))
      (callEntryState sourceTU_fn_unzGetOffset64 m os [.ptr b 0]) := by
  have hstrong : WPTerm prog cfg ext
      (fun rv m' os' => Zlib.Proof.MemBlocksUnchanged m m' ∧ os' = os ∧ rv = .int .u64 (if ok = 0 ∨ (count ≠ 0 ∧ count ≠ 65535 ∧ n = count) then 0 else pos))
      (callEntryState sourceTU_fn_unzGetOffset64 m os [.ptr b 0]) := by
    apply vcFn_callState (specs := noSpecs cfg ext prog) (annBody := annotateCStmt {} sourceTU_fn_unzGetOffset64.body)
      (pre := fun m _ args => args = [.ptr b 0] ∧ StructAt prog.tags m b 0 schema false (vals n pos ok) ∧ StructAt prog.tags m b 104 giSchema false (giVals count))
      (post := fun m os _ rv m' os' => Zlib.Proof.MemBlocksUnchanged m m' ∧ os' = os ∧ rv = .int .u64 (if ok = 0 ∨ (count ≠ 0 ∧ count ≠ 65535 ∧ n = count) then 0 else pos))
      (by simpa [sourceTU_fn_unzGetOffset64] using hfn) rfl (erase_annotateCStmt {} _)
    · intro p hp
      simp only [sourceTU_fn_unzGetOffset64, List.mem_cons, List.not_mem_nil, or_false] at hp
      subst p; rfl
    · right
      refine ⟨rfl, ?_⟩
      intro _ _ _ rv _ _ h
      obtain ⟨_, _, rfl⟩ := h
      exact ⟨_, rfl⟩
    · intro _ _ _ _ _ _ _ hle hblocks h
      exact ⟨⟨Nat.le_trans h.1.1 hle, fun b => (hblocks b).trans (h.1.2 b)⟩, h.2⟩
    · exact getOffset_vc cfg ext prog b n pos ok count
    · rfl
    · intro pv hp
      simp [sourceTU_fn_unzGetOffset64] at hp
      subst pv
      exact Or.inr ⟨_, _, rfl⟩
    · exact ⟨rfl, hs, hgi⟩

  exact WPTerm.mono (fun _ _ _ h => h.2.2) hstrong

/-- The translated public reader API terminates without undefined behavior and
    every returned execution yields the ZIP directory offset specified by its
    actual initialized fields. -/
theorem getOffset_safeAndReturns {prog : Prog} {m : Mem} {os : OSState} {b : BlockId}
    {n pos ok count : BitVec IntKind.u64.bits}
    (hfn : prog.fns "unzGetOffset64" = some sourceTU_fn_unzGetOffset64)
    (hs : StructAt prog.tags m b 0 schema false (vals n pos ok))
    (hgi : StructAt prog.tags m b 104 giSchema false (giVals count)) :
    TerminatesSafely prog cfg ext (callEntryState sourceTU_fn_unzGetOffset64 m os [.ptr b 0]) ∧
    ∀ rv m' os', Star (Step prog cfg ext)
      (callEntryState sourceTU_fn_unzGetOffset64 m os [.ptr b 0]) (.returned rv m' os') →
      rv = .int .u64 (if ok = 0 ∨ (count ≠ 0 ∧ count ≠ 65535 ∧ n = count) then 0 else pos) := by
  have h := getOffset_callEntry cfg ext (os := os) hfn hs hgi
  exact ⟨h.terminatesSafely, fun _ _ _ hr => h.post hr⟩

/-- Instantiation in the actual single-translation-unit program. -/
theorem standalone_lookup : (progOfTUs [sourceTU]).fns "unzGetOffset64" = some sourceTU_fn_unzGetOffset64 := by cbv
theorem standalone_tags : (progOfTUs [sourceTU]).tags = tags := by cbv

theorem standalone_safeAndReturns {m : Mem} {os : OSState} {b : BlockId}
    {n pos ok count : BitVec IntKind.u64.bits}
    (hs : StructAt (progOfTUs [sourceTU]).tags m b 0 schema false (vals n pos ok))
    (hgi : StructAt (progOfTUs [sourceTU]).tags m b 104 giSchema false (giVals count)) :
    TerminatesSafely (progOfTUs [sourceTU]) cfg ext (callEntryState sourceTU_fn_unzGetOffset64 m os [.ptr b 0]) ∧
    ∀ rv m' os', Star (Step (progOfTUs [sourceTU]) cfg ext)
      (callEntryState sourceTU_fn_unzGetOffset64 m os [.ptr b 0]) (.returned rv m' os') →
      rv = .int .u64 (if ok = 0 ∨ (count ≠ 0 ∧ count ≠ 65535 ∧ n = count) then 0 else pos) :=
  getOffset_safeAndReturns cfg ext standalone_lookup hs hgi

theorem null_vc (prog : Prog) :
    vcFn prog cfg (noSpecs cfg ext prog) sourceTU_fn_unzGetOffset64
      (annotateCStmt {} sourceTU_fn_unzGetOffset64.body)
      (fun _ _ args => args = [.null])
      (fun _ _ _ rv _ _ => rv = .int .u64 0) := by
  intro m os args hvt hlen hp
  subst args
  dsimp only [sourceTU_fn_unzGetOffset64, annotateCStmt, annotateCStmtAux, annotateCStmtListAux,
    fnEntryState, fnEntryPost, List.length_cons, List.length_nil, List.take_succ_cons,
    List.take_zero, List.zip, List.zipWith, List.reverse, List.reverseAux, List.map]
  simp only [List.contains_nil, Bool.false_eq_true, ↓reduceIte]
  vc_unfold
  vc_unfold
  vc_unfold
  vc_unfold
  vc_unfold
  simp only [sizeofTy_ptr, alignofTy_ptr, ptrDiffLimit_val]
  refine ⟨by decide, by decide, ?_⟩
  vc_unfold
  simp
  intro h; cases h

theorem null_callEntry {prog : Prog} {m : Mem} {os : OSState}
    (hfn : prog.fns "unzGetOffset64" = some sourceTU_fn_unzGetOffset64) :
    WPTerm prog cfg ext (fun rv _ _ => rv = .int .u64 0)
      (callEntryState sourceTU_fn_unzGetOffset64 m os [.null]) := by
  apply vcFn_callState (specs := noSpecs cfg ext prog) (annBody := annotateCStmt {} sourceTU_fn_unzGetOffset64.body)
    (pre := fun _ _ args => args = [.null])
    (post := fun _ _ _ rv _ _ => rv = .int .u64 0)
    (by simpa [sourceTU_fn_unzGetOffset64] using hfn) rfl (erase_annotateCStmt {} _)
  · intro p hp
    simp only [sourceTU_fn_unzGetOffset64, List.mem_cons, List.not_mem_nil, or_false] at hp
    subst p; rfl
  · right
    refine ⟨rfl, ?_⟩
    intro _ _ _ rv _ _ h
    subst rv
    exact ⟨_, rfl⟩
  · intro _ _ _ _ _ _ _ _ _ h
    exact h
  · exact null_vc cfg ext prog
  · rfl
  · intro pv hp
    simp [sourceTU_fn_unzGetOffset64] at hp
    subst pv
    exact Or.inl rfl
  · rfl

theorem standalone_null_safeAndReturns {m : Mem} {os : OSState} :
    TerminatesSafely (progOfTUs [sourceTU]) cfg ext (callEntryState sourceTU_fn_unzGetOffset64 m os [.null]) ∧
    ∀ rv m' os', Star (Step (progOfTUs [sourceTU]) cfg ext)
      (callEntryState sourceTU_fn_unzGetOffset64 m os [.null]) (.returned rv m' os') → rv = .int .u64 0 := by
  have h := null_callEntry cfg ext (m := m) (os := os) standalone_lookup
  exact ⟨h.terminatesSafely, fun _ _ _ hr => h.post hr⟩

open Zlib.Clients.MiniZipCommand (miniunz)

private theorem linkedLookup : miniunz.program.fns "unzGetOffset64" = some sourceTU_fn_unzGetOffset64 := by
  change miniunz.program.fns sourceTU_fn_unzGetOffset64.name = some sourceTU_fn_unzGetOffset64
  apply Zlib.Proof.Clients.Contrib.commandClientLookup (cmd := .miniunz) (tu := sourceTU)
  · exact .tail _ (.head _)
  · exact List.getElem_mem (l := sourceTU.items) (n := 148) (by decide)

/-- The linked reader returns zero for a null archive handle. -/
theorem linkedNullOffset {m : Mem} {os : OSState} (userExt : ExtHandler) :
    WPTerm miniunz.program Zlib.Spec.zlibPointerConfig (Zlib.Spec.zlibExt userExt)
      (fun rv _ _ => rv = .int .u64 0) (callEntryState sourceTU_fn_unzGetOffset64 m os [.null]) :=
  null_callEntry _ _ linkedLookup

/-- The linked reader queries the four initialized fields of its archive handle. -/
theorem linkedOffset {m : Mem} {os : OSState} {b : BlockId}
    {n pos ok count : BitVec IntKind.u64.bits} (userExt : ExtHandler)
    (reader : StructAt miniunz.program.tags m b 0 schema false (vals n pos ok))
    (info : StructAt miniunz.program.tags m b 104 giSchema false (giVals count)) :
    WPTerm miniunz.program Zlib.Spec.zlibPointerConfig (Zlib.Spec.zlibExt userExt)
      (fun rv _ _ => rv = .int .u64 (if ok = 0 ∨ (count ≠ 0 ∧ count ≠ 65535 ∧ n = count) then 0 else pos))
      (callEntryState sourceTU_fn_unzGetOffset64 m os [.ptr b 0]) :=
  getOffset_callEntry _ _ linkedLookup reader info

set_option maxHeartbeats 8000000
set_option cbv.maxSteps 2000000

private def requiredTags (env : TypeEnv) :=
  ["unz_global_info64_s", "zlib_filefunc64_32_def_s", "zlib_filefunc64_def_s",
   "unz_file_info64_s", "unz_file_info64_internal_s", "tm_unz_s"].map (fun name => env.lookup name)

private theorem tagsOK : requiredTags miniunz.program.tags = requiredTags tags := by
  rw [progOfTUs_tags, List.flatMap_append, Zlib.Proof.collectTagEnv_append]
  cbv

private theorem tagLength : miniunz.program.tags.length = 38 := by
  rw [progOfTUs_tags, List.flatMap_append, Zlib.Proof.collectTagEnv_append]
  cbv

private theorem layoutCertificate :
  (sizeofTy miniunz.program.tags schema.ty = 368) ∧
  (alignofTy miniunz.program.tags schema.ty = 8) ∧
  (sizeofTy miniunz.program.tags giSchema.ty = 16) ∧
  (alignofTy miniunz.program.tags giSchema.ty = 8) ∧
  (fieldLayout? miniunz.program.tags schema.ty "gi" = some (104, .typedef "unz_global_info64" (.structTy "unz_global_info64_s"))) ∧
  (fieldLayout? miniunz.program.tags schema.ty "num_file" = some (128, zposTy)) ∧
  (fieldLayout? miniunz.program.tags schema.ty "pos_in_central_dir" = some (136, zposTy)) ∧
  (fieldLayout? miniunz.program.tags schema.ty "current_file_ok" = some (144, zposTy)) ∧
  (fieldLayout? miniunz.program.tags giSchema.ty "number_entry" = some (0, zposTy)) := by
  have hs := tagsOK
  simp only [requiredTags, List.map_cons, List.map_nil, List.cons.injEq] at hs
  obtain ⟨h1,h2,h3,h4,h5,h6,_⟩ := hs
  conv at h1 => rhs; cbv
  conv at h2 => rhs; cbv
  conv at h3 => rhs; cbv
  conv at h4 => rhs; cbv
  conv at h5 => rhs; cbv
  conv at h6 => rhs; cbv
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    conv => lhs; arg 2; cbv
    first
    | (unfold sizeofTy; rw [tagLength]; simp only [sizeofAux, sizeofStructFields, alignofAux, alignofFields, *]; all_goals cbv)
    | (unfold alignofTy; rw [tagLength]; simp only [alignofAux, alignofFields, *]; all_goals cbv)
    | (simp only [fieldLayout?, CTy.unqual, *];
       conv => lhs; whnf;
       simp only [sizeofTy, alignofTy, tagLength, sizeofAux, sizeofStructFields, alignofAux, alignofFields, *]; all_goals cbv)

theorem linkedSchemaOK : StructLayoutOK miniunz.program.tags schema := by
  obtain ⟨sz, al, gs, ga, f1, f2, f3, f4, f5⟩ := layoutCertificate
  refine ⟨sz, al, by decide, nodup_of_fieldsAllDistinct (by decide), by decide, by decide, ?_, ?_⟩
  · intro f hf
    simp only [schema, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl <;> assumption
  · intro f hf
    simp only [schema, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · simpa only [sizeofTy, alignofTy, giSchema, sizeofAux, alignofAux] using And.intro gs ga
    all_goals simp only [sizeofTy, alignofTy, tagLength, zposTy, sizeofAux, alignofAux, IntKind.bytes, IntKind.align, IntKind.bits, Nat.reduceDiv, and_self]

theorem linkedGiSchemaOK : StructLayoutOK miniunz.program.tags giSchema := by
  obtain ⟨sz, al, gs, ga, f1, f2, f3, f4, f5⟩ := layoutCertificate
  refine ⟨gs, ga, by decide, nodup_of_fieldsAllDistinct (by decide), by decide, by decide, ?_, ?_⟩
  · intro f hf
    simp only [giSchema, List.mem_cons, List.not_mem_nil, or_false] at hf
    subst f
    exact f5
  · intro f hf
    simp only [giSchema, List.mem_cons, List.not_mem_nil, or_false] at hf
    subst f
    simp only [sizeofTy, alignofTy, tagLength, zposTy, sizeofAux, alignofAux, IntKind.bytes, IntKind.align, IntKind.bits, Nat.reduceDiv, and_self]


end Zlib.Proof.Clients.MiniZipOffset

open C99 Machine C99.Sem C99.Spec C99.Proof VCGen VCGen.Call Zlib.MiniZip.unzip Zlib.Proof.Clients.MiniZipOffset
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
namespace Zlib.Proof.Clients.MiniZipUpper

def pre (prog : Prog) (b : BlockId) (n pos ok count : BitVec IntKind.u64.bits) (m : Mem) (_ : OSState) (args : List Val) : Prop :=
  args = [.ptr b 0] ∧ StructAt prog.tags m b 0 schema false (vals n pos ok) ∧ StructAt prog.tags m b 104 giSchema false (giVals count)
def expected (n pos ok count : BitVec IntKind.u64.bits) : Val :=
  .int .u64 (if ok = 0 ∨ (count ≠ 0 ∧ count ≠ 65535 ∧ n = count) then 0 else pos)

noncomputable def getterSpec (prog : Prog) (cfg : PointerConfig) (ext : ExtHandler) (b : BlockId)
    (n pos ok count : BitVec IntKind.u64.bits)
    (hfn : prog.fns "unzGetOffset64" = some sourceTU_fn_unzGetOffset64) :=
  Zlib.Proof.FrozenCallSpec.of_vcFn_ro (noSpecs cfg ext prog) sourceTU_fn_unzGetOffset64
    (annotateCStmt {} sourceTU_fn_unzGetOffset64.body)
    (pre prog b n pos ok count) (fun _ rv => rv = expected n pos ok count)
    (by simpa [sourceTU_fn_unzGetOffset64] using hfn) (erase_annotateCStmt {} _)
    (by intro p hp; simp only [sourceTU_fn_unzGetOffset64, List.mem_cons, List.not_mem_nil, or_false] at hp; subst p; rfl)
    (Or.inl rfl)
    (by
      intro mc m os args bs hslot hp
      obtain ⟨hargs, hs, hg⟩ := hp
      exact ⟨hargs, hs.of_regSlotExt hslot.abs_clean hslot.agree, hg.of_regSlotExt hslot.abs_clean hslot.agree⟩)
    (getOffset_vc cfg ext prog b n pos ok count)

noncomputable def specs (prog : Prog) (cfg : PointerConfig) (ext : ExtHandler) (b : BlockId)
    (n pos ok count : BitVec IntKind.u64.bits)
    (hfn : prog.fns "unzGetOffset64" = some sourceTU_fn_unzGetOffset64) : SpecEnv prog cfg ext :=
  fun sym => if sym == "unzGetOffset64" then some (getterSpec prog cfg ext b n pos ok count hfn).spec else none

theorem upper_vc (prog : Prog) (cfg : PointerConfig) (ext : ExtHandler) (b : BlockId)
    (n pos ok count : BitVec IntKind.u64.bits)
    (hfn : prog.fns "unzGetOffset64" = some sourceTU_fn_unzGetOffset64)
    (hglobal : (prog.fnStatics "unzGetOffset" ++ prog.globalEnv).lookup "unzGetOffset64" = none)
    (henum : enumConst? prog.tags "unzGetOffset64" = none)
    (hproto : prog.fnProtos "unzGetOffset64" = some (sourceTU_fn_unzGetOffset64.retTy, sourceTU_fn_unzGetOffset64.params.map (·.ty), false)) :
    vcFn prog cfg (specs prog cfg ext b n pos ok count hfn) sourceTU_fn_unzGetOffset
      (annotateCStmt {} sourceTU_fn_unzGetOffset.body)
      (pre prog b n pos ok count)
      (fun _ _ _ rv _ _ => rv = expected n pos ok count) := by
  intro m os args hvt hlen hp
  obtain ⟨rfl, hs, hg⟩ := hp
  dsimp only [sourceTU_fn_unzGetOffset, annotateCStmt, annotateCStmtAux, annotateCStmtListAux,
    fnEntryState, fnEntryPost, List.length_cons, List.length_nil, List.take_succ_cons,
    List.take_zero, List.zip, List.zipWith, List.reverse, List.reverseAux, List.map]
  simp only [List.contains_nil, Bool.false_eq_true, ↓reduceIte]
  vc_unfold
  vc_unfold
  vc_unfold
  vc_unfold
  vc_unfold
  simp only [ptrDiffLimit_val]
  refine ⟨by rw [← sizeofTy_unqual]; simp only [CTy.unqual, sizeofTy_int]; decide, by rw [← alignofTy_unqual]; simp only [CTy.unqual, alignofTy_int]; decide, ?_⟩
  vc_unfold
  constructor
  · intro h; exact (h rfl).elim
  · intro _
    rw [hglobal, hproto, henum]
    vc_unfold
    simp only [specs, beq_self_eq_true, ↓reduceIte, Option.map]
    let c := getterSpec prog cfg ext b n pos ok count hfn
    change _
    rw [c.sym_eq, c.retTy_eq, c.paramTys_eq, c.variadic_eq]
    simp only [sourceTU_fn_unzGetOffset64]
    vc_unfold
    have hco : coerceCallArgs m [CTy.typedef "unzFile" (CTy.typedef "voidp" CTy.void.ptr)] false [(.ptr b 0, CTy.void.ptr)] = some [.ptr b 0] := by rfl
    rw [hco, c.pre_eq, c.post_eq]
    refine ⟨⟨rfl, hs, hg⟩, ?_⟩
    intro rv m' os' hp
    obtain ⟨_, _, rfl⟩ := hp
    vc_unfold
    unfold expected
    vc_unfold
    constructor
    · exact ⟨_, rfl⟩
    · intro _ h; subst_vars; rfl

theorem upper_callEntry {prog : Prog} (cfg : PointerConfig) (ext : ExtHandler) {m : Mem} {os : OSState} {b : BlockId}
    {n pos ok count : BitVec IntKind.u64.bits}
    (hfn : prog.fns "unzGetOffset64" = some sourceTU_fn_unzGetOffset64)
    (hupper : prog.fns "unzGetOffset" = some sourceTU_fn_unzGetOffset)
    (hglobal : (prog.fnStatics "unzGetOffset" ++ prog.globalEnv).lookup "unzGetOffset64" = none)
    (henum : enumConst? prog.tags "unzGetOffset64" = none)
    (hproto : prog.fnProtos "unzGetOffset64" = some (sourceTU_fn_unzGetOffset64.retTy, sourceTU_fn_unzGetOffset64.params.map (·.ty), false))
    (hs : StructAt prog.tags m b 0 schema false (vals n pos ok))
    (hg : StructAt prog.tags m b 104 giSchema false (giVals count)) :
    WPTerm prog cfg ext (fun rv _ _ => rv = expected n pos ok count)
      (callEntryState sourceTU_fn_unzGetOffset m os [.ptr b 0]) := by
  apply vcFn_callState (specs := specs prog cfg ext b n pos ok count hfn)
    (annBody := annotateCStmt {} sourceTU_fn_unzGetOffset.body)
    (pre := pre prog b n pos ok count)
    (post := fun _ _ _ rv _ _ => rv = expected n pos ok count)
    (by simpa [sourceTU_fn_unzGetOffset] using hupper) rfl (erase_annotateCStmt {} _)
  · intro p hp
    simp only [sourceTU_fn_unzGetOffset, List.mem_cons, List.not_mem_nil, or_false] at hp
    subst p; rfl
  · right
    refine ⟨rfl, ?_⟩
    intro _ _ _ rv _ _ h
    subst rv
    exact ⟨_, rfl⟩
  · intro _ _ _ _ _ _ _ _ _ h
    exact h
  · exact upper_vc prog cfg ext b n pos ok count hfn hglobal henum hproto
  · rfl
  · intro pv hp
    simp [sourceTU_fn_unzGetOffset] at hp
    subst pv
    exact Or.inr ⟨_, _, rfl⟩
  · exact ⟨rfl, hs, hg⟩

theorem upper_null_vc (prog : Prog) (cfg : PointerConfig) (ext : ExtHandler) :
    vcFn prog cfg (noSpecs cfg ext prog) sourceTU_fn_unzGetOffset
      (annotateCStmt {} sourceTU_fn_unzGetOffset.body)
      (fun _ _ args => args = [.null]) (fun _ _ _ rv _ _ => rv = .int .u64 0) := by
  intro m os args hvt hlen hp
  subst args
  dsimp only [sourceTU_fn_unzGetOffset, annotateCStmt, annotateCStmtAux, annotateCStmtListAux,
    fnEntryState, fnEntryPost, List.length_cons, List.length_nil, List.take_succ_cons,
    List.take_zero, List.zip, List.zipWith, List.reverse, List.reverseAux, List.map]
  simp only [List.contains_nil, Bool.false_eq_true, ↓reduceIte]
  vc_unfold
  vc_unfold
  vc_unfold
  vc_unfold
  vc_unfold
  simp only [ptrDiffLimit_val]
  refine ⟨by rw [← sizeofTy_unqual]; simp only [CTy.unqual, sizeofTy_int]; decide,
    by rw [← alignofTy_unqual]; simp only [CTy.unqual, alignofTy_int]; decide, ?_⟩
  vc_unfold
  simp
  intro h; cases h

theorem upper_null_callEntry {prog : Prog} (cfg : PointerConfig) (ext : ExtHandler) {m : Mem} {os : OSState}
    (hupper : prog.fns "unzGetOffset" = some sourceTU_fn_unzGetOffset) :
    WPTerm prog cfg ext (fun rv _ _ => rv = .int .u64 0)
      (callEntryState sourceTU_fn_unzGetOffset m os [.null]) := by
  apply vcFn_callState (specs := noSpecs cfg ext prog)
    (annBody := annotateCStmt {} sourceTU_fn_unzGetOffset.body)
    (pre := fun _ _ args => args = [.null]) (post := fun _ _ _ rv _ _ => rv = .int .u64 0)
    (by simpa [sourceTU_fn_unzGetOffset] using hupper) rfl (erase_annotateCStmt {} _)
  · intro p hp
    simp only [sourceTU_fn_unzGetOffset, List.mem_cons, List.not_mem_nil, or_false] at hp
    subst p; rfl
  · right
    refine ⟨rfl, ?_⟩
    intro _ _ _ rv _ _ h
    subst rv
    exact ⟨_, rfl⟩
  · intro _ _ _ _ _ _ _ _ _ h
    exact h
  · exact upper_null_vc prog cfg ext
  · rfl
  · intro pv hp
    simp [sourceTU_fn_unzGetOffset] at hp
    subst pv
    exact Or.inl rfl
  · rfl
private def standalone : Prog := progOfTUs [sourceTU]
private theorem standalone_getter : standalone.fns "unzGetOffset64" = some sourceTU_fn_unzGetOffset64 := by cbv
private theorem standalone_upper : standalone.fns "unzGetOffset" = some sourceTU_fn_unzGetOffset := by cbv
private theorem standalone_global : (standalone.fnStatics "unzGetOffset" ++ standalone.globalEnv).lookup "unzGetOffset64" = none := by cbv
private theorem standalone_enum : enumConst? standalone.tags "unzGetOffset64" = none := by cbv
private theorem standalone_proto : standalone.fnProtos "unzGetOffset64" = some (sourceTU_fn_unzGetOffset64.retTy, sourceTU_fn_unzGetOffset64.params.map (·.ty), false) := by cbv

theorem standalone_upper_nonnull (cfg : PointerConfig) (ext : ExtHandler) {m : Mem} {os : OSState} {b : BlockId}
    {n pos ok count : BitVec IntKind.u64.bits}
    (hs : StructAt standalone.tags m b 0 schema false (vals n pos ok))
    (hg : StructAt standalone.tags m b 104 giSchema false (giVals count)) :
    WPTerm standalone cfg ext (fun rv _ _ => rv = expected n pos ok count)
      (callEntryState sourceTU_fn_unzGetOffset m os [.ptr b 0]) :=
  upper_callEntry cfg ext standalone_getter standalone_upper standalone_global standalone_enum standalone_proto hs hg

theorem standalone_upper_null (cfg : PointerConfig) (ext : ExtHandler) {m : Mem} {os : OSState} :
    WPTerm standalone cfg ext (fun rv _ _ => rv = .int .u64 0)
      (callEntryState sourceTU_fn_unzGetOffset m os [.null]) :=
  upper_null_callEntry cfg ext standalone_upper
end Zlib.Proof.Clients.MiniZipUpper

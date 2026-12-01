import Zlib.Proof.Clients.MiniZipOffset
import VCGen.LibcSpecs
open C99 Machine C99.Sem C99.Spec C99.Proof VCGen VCGen.Call Zlib.MiniZip.unzip Zlib.Proof.Clients.MiniZipOffset
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
namespace Zlib.Proof.Clients.MiniZipGlobal

/-- C17 6.5.16.1p3 for the 16-byte `s->gi` source and output.
    In the same allocation, the ranges are identical or disjoint. -/
def GlobalInfoAssignmentOK (reader output : BlockId) (off : Int64) : Prop :=
  off.toInt = 104 ∨ DisjointByteRanges reader 104 16 output off 16

/-- Within the reader allocation, only the source itself or a disjoint slice is legal. -/
theorem sameAllocationAssignment (b : BlockId) (off : Int64) :
    GlobalInfoAssignmentOK b b off ↔
      off.toInt = 104 ∨ off.toInt + 16 ≤ 104 ∨ 120 ≤ off.toInt := by
  simp [GlobalInfoAssignmentOK, DisjointByteRanges, or_comm]

def noSpecs (prog : Prog) (cfg : PointerConfig) (ext : ExtHandler) : SpecEnv prog cfg ext := SpecEnv.empty prog cfg ext

theorem global_vc (prog : Prog) (cfg : PointerConfig) (ext : ExtHandler) (b out : BlockId) (off : Int64) (bs : List MemByte) :
    vcFn prog cfg (noSpecs prog cfg ext) sourceTU_fn_unzGetGlobalInfo64
      (annotateCStmt {} sourceTU_fn_unzGetGlobalInfo64.body)
      (fun m _ args => args = [.ptr b 0, .ptr out off] ∧ StructAt prog.tags m b 0 schema false FieldVals.empty ∧
        m.readBytes b 104 16 = some bs ∧ Writable m (.ptr out off) 16 ∧ GlobalInfoAssignmentOK b out off)
      (fun m _ _ rv m' _ => rv = .int .i32 0 ∧ m'.readBytes out off 16 = some bs ∧ ∀ other, other ≠ out → m'.blocks other = m.blocks other) := by
  intro m os args hvt hlen hp
  obtain ⟨rfl, hs, hread, hwritable, hcompat⟩ := hp
  have hsize : sizeofTy prog.tags (.structTy "unz_global_info64_s") = 16 := by
    have h := (hs.layoutOK.fieldSizesAligns ⟨"gi", 104, .typedef "unz_global_info64" (.structTy "unz_global_info64_s"), 16, 8⟩ (by simp [schema])).1
    rw [← sizeofTy_unqual] at h
    exact h
  dsimp only [sourceTU_fn_unzGetGlobalInfo64, annotateCStmt, annotateCStmtAux, annotateCStmtListAux,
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
      vc_unfold
      have hfield : fieldLayout? prog.tags unzTy "gi" = some (104, .typedef "unz_global_info64" (.structTy "unz_global_info64_s")) := by
        exact hs.layoutOK.fieldLayoutSome ⟨"gi", 104, .typedef "unz_global_info64" (.structTy "unz_global_info64_s"), 16, 8⟩ (by simp [schema])
      conv at hfield => lhs; arg 2; cbv
      rw [← fieldLayout?_unqual]
      simp only [CTy.unqual]
      rw [hfield]
      simp only [CTy.unqual, true_and]
      obtain ⟨blk, hb, _, _, _⟩ := hs.cell
      refine ⟨⟨blk, hb⟩, ?_⟩
      rw [← sizeofTy_unqual]
      simp only [CTy.unqual, hsize]
      change m.readBytes b (Int64.ofInt (Int64.toInt 0 + ((104 : Nat) : Int))) 16 = some bs at hread
      rw [hread]
      vc_unfold
      obtain ⟨bout, oout, oblk, heq, hout, hperm, hin⟩ := hwritable
      cases heq
      obtain ⟨_, _, _, _, hlen⟩ := readBytes_spec hread
      obtain ⟨m', hw⟩ := writeBytes_eq_some (bs := bs) hout hperm (by rw [hlen]; exact hin)
      refine ⟨⟨oblk, hout⟩, hlen, ?_⟩
      rw [hw]
      have hcopy := readBytes_writeBytes_same hout hw
      have result : m'.readBytes out off 16 = some bs ∧ ∀ other, other ≠ out → m'.blocks other = m.blocks other :=
        ⟨by simpa only [hlen] using hcopy, fun other hne => writeBytes_blocks_ne hw hne⟩
      rcases hcompat with hother | hexact | hbefore | hafter
      · exact result
      · exact result
      · exact result
      · exact result

theorem global_callEntry {prog : Prog} (cfg : PointerConfig) (ext : ExtHandler)
    {m : Mem} {os : OSState} {b out : BlockId} {off : Int64} {bs : List MemByte}
    (hfn : prog.fns "unzGetGlobalInfo64" = some sourceTU_fn_unzGetGlobalInfo64)
    (hs : StructAt prog.tags m b 0 schema false FieldVals.empty)
    (hread : m.readBytes b 104 16 = some bs)
    (hwritable : Writable m (.ptr out off) 16)
    (hcompat : GlobalInfoAssignmentOK b out off) :
    WPTerm prog cfg ext (fun rv m' _ => rv = .int .i32 0 ∧ m'.readBytes out off 16 = some bs ∧ ∀ other, other ≠ out → m'.blocks other = m.blocks other)
      (callEntryState sourceTU_fn_unzGetGlobalInfo64 m os [.ptr b 0, .ptr out off]) := by
  apply vcFn_callState (specs := noSpecs prog cfg ext)
    (annBody := annotateCStmt {} sourceTU_fn_unzGetGlobalInfo64.body)
    (pre := fun m _ args => args = [.ptr b 0, .ptr out off] ∧ StructAt prog.tags m b 0 schema false FieldVals.empty ∧ m.readBytes b 104 16 = some bs ∧ Writable m (.ptr out off) 16 ∧ GlobalInfoAssignmentOK b out off)
    (post := fun m _ _ rv m' _ => rv = .int .i32 0 ∧ m'.readBytes out off 16 = some bs ∧ ∀ other, other ≠ out → m'.blocks other = m.blocks other)
    (by simpa [sourceTU_fn_unzGetGlobalInfo64] using hfn) rfl (erase_annotateCStmt {} _)
  · intro p hp
    simp only [sourceTU_fn_unzGetGlobalInfo64, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> rfl
  · right
    refine ⟨rfl, ?_⟩
    intro _ _ _ rv _ _ h
    rw [h.1]
    exact ⟨_, rfl⟩
  · intro _ _ _ _ m1 m2 _ _ hblocks h
    refine ⟨h.1, ?_, ?_⟩
    · unfold Mem.readBytes at h ⊢
      rw [hblocks]
      exact h.2.1
    · intro other hne
      rw [hblocks]
      exact h.2.2 other hne
  · exact global_vc prog cfg ext b out off bs
  · rfl
  · intro pv hp
    simp [sourceTU_fn_unzGetGlobalInfo64] at hp
    rcases hp with rfl | rfl <;> exact Or.inr ⟨_, _, rfl⟩
  · exact ⟨rfl, hs, hread, hwritable, hcompat⟩

theorem null_vc (prog : Prog) (cfg : PointerConfig) (ext : ExtHandler) (p : Val) :
    vcFn prog cfg (noSpecs prog cfg ext) sourceTU_fn_unzGetGlobalInfo64
      (annotateCStmt {} sourceTU_fn_unzGetGlobalInfo64.body)
      (fun _ _ args => args = [.null, p])
      (fun _ _ _ rv _ _ => rv = .int .i32 (BitVec.ofInt 32 (-102))) := by
  intro m os args hvt hlen hp
  subst args
  dsimp only [sourceTU_fn_unzGetGlobalInfo64, annotateCStmt, annotateCStmtAux, annotateCStmtListAux,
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
  constructor
  · intro _; decide
  · intro h; cases h

theorem null_callEntry {prog : Prog} (cfg : PointerConfig) (ext : ExtHandler)
    {m : Mem} {os : OSState} (p : Val)
    (hfn : prog.fns "unzGetGlobalInfo64" = some sourceTU_fn_unzGetGlobalInfo64)
    (hp : ValScalarTyped (sourceTU_fn_unzGetGlobalInfo64.params[1]!.ty) p) :
    WPTerm prog cfg ext (fun rv _ _ => rv = .int .i32 (BitVec.ofInt 32 (-102)))
      (callEntryState sourceTU_fn_unzGetGlobalInfo64 m os [.null, p]) := by
  apply vcFn_callState (specs := noSpecs prog cfg ext)
    (annBody := annotateCStmt {} sourceTU_fn_unzGetGlobalInfo64.body)
    (pre := fun _ _ args => args = [.null, p])
    (post := fun _ _ _ rv _ _ => rv = .int .i32 (BitVec.ofInt 32 (-102)))
    (by simpa [sourceTU_fn_unzGetGlobalInfo64] using hfn) rfl (erase_annotateCStmt {} _)
  · intro q hq
    simp only [sourceTU_fn_unzGetGlobalInfo64, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl <;> rfl
  · right
    refine ⟨rfl, ?_⟩
    intro _ _ _ rv _ _ h
    rw [h]
    exact ⟨_, rfl⟩
  · intro _ _ _ _ _ _ _ _ _ h
    exact h
  · exact null_vc prog cfg ext p
  · rfl
  · intro pv h
    simp [sourceTU_fn_unzGetGlobalInfo64] at h
    rcases h with rfl | rfl
    · exact Or.inl rfl
    · exact hp
  · rfl

open Zlib.Clients.MiniZipCommand
private theorem linkedLookup : miniunz.program.fns "unzGetGlobalInfo64" = some sourceTU_fn_unzGetGlobalInfo64 := by
  change miniunz.program.fns sourceTU_fn_unzGetGlobalInfo64.name = some sourceTU_fn_unzGetGlobalInfo64
  apply Zlib.Proof.Clients.Contrib.commandClientLookup (cmd := .miniunz) (tu := sourceTU)
  · exact .tail _ (.head _)
  · exact List.getElem_mem (l := sourceTU.items) (n := 122) (by decide)

/-- A live archive's global-info bytes are copied exactly to writable output.
    Blocks outside the output are unchanged. -/
theorem linkedGlobalInfo {m : Mem} {os : OSState} {b out : BlockId} {off : Int64} {bs : List MemByte}
    (userExt : ExtHandler)
    (reader : StructAt miniunz.program.tags m b 0 schema false FieldVals.empty)
    (globalInfo : m.readBytes b 104 16 = some bs)
    (output : TypedCell miniunz.program.tags m (.ptr out off) (.structTy "unz_global_info64_s"))
    (hcompat : GlobalInfoAssignmentOK b out off) :
    WPTerm miniunz.program Zlib.Spec.zlibPointerConfig (Zlib.Spec.zlibExt userExt)
      (fun rv m' _ => rv = .int .i32 0 ∧ m'.readBytes out off 16 = some bs ∧ ∀ other, other ≠ out → m'.blocks other = m.blocks other)
      (callEntryState sourceTU_fn_unzGetGlobalInfo64 m os [.ptr b 0, .ptr out off]) :=
  by
    have hsize : sizeofTy miniunz.program.tags (.structTy "unz_global_info64_s") = 16 :=
      linkedGiSchemaOK.sizeEq
    obtain ⟨out', off', oblk, heq, hout, hperm, hin, _⟩ := output
    cases heq
    have writable : Writable m (.ptr out off) 16 := ⟨out, off, oblk, rfl, hout, hperm, by simpa [hsize] using hin⟩
    exact global_callEntry _ _ linkedLookup reader globalInfo writable hcompat

/-- Null archive handles return UNZ_PARAMERROR, independently of the output pointer. -/
theorem linkedNullGlobalInfo {m : Mem} {os : OSState} (p : Val) (userExt : ExtHandler)
    (hp : ValScalarTyped (sourceTU_fn_unzGetGlobalInfo64.params[1]!.ty) p) :
    WPTerm miniunz.program Zlib.Spec.zlibPointerConfig (Zlib.Spec.zlibExt userExt)
      (fun rv _ _ => rv = .int .i32 (BitVec.ofInt 32 (-102)))
      (callEntryState sourceTU_fn_unzGetGlobalInfo64 m os [.null, p]) :=
  null_callEntry _ _ p linkedLookup hp
end Zlib.Proof.Clients.MiniZipGlobal

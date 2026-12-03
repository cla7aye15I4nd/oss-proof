import Zstd.Proof.Version
import Zstd.Proof.ErrorFlag
import VCGen.Stateless
import VCGen.AutoCore
import Zstd.Proof.Inferred
import Zstd.Proof.Inferred2

namespace Zstd.Proof
open C99 Machine C99.Sem C99.Spec C99.Proof VCGen VCGen.Call Zstd.Spec Zstd.Common

private theorem number_body (prog : Prog) :
    ConstQueryBody prog strict Libc.ExtStep commonTU_fn_ZSTD_versionNumber (.int .u32 10600) := by
  intro m os args _ _ ha
  subst args
  dsimp only [commonTU_fn_ZSTD_versionNumber, annotateCStmt, annotateCStmtAux, annotateCStmtListAux,
    fnEntryState, fnEntryPost]
  vc_unfold
  vc_unfold
  decide

private theorem deterministic_body (prog : Prog) :
    ConstQueryBody prog strict Libc.ExtStep commonTU_fn_ZSTD_isDeterministicBuild (.int .i32 1) := by
  intro m os args _ _ ha
  subst args
  dsimp only [commonTU_fn_ZSTD_isDeterministicBuild, annotateCStmt, annotateCStmtAux,
    annotateCStmtListAux, fnEntryState, fnEntryPost]
  vc_unfold
  vc_unfold
  decide

/-- Evaluation of the pointer initializer for the fallback error string. -/
private theorem writeStringPtr (m : Mem) (b pb : BlockId) (off poff : Int64) (el : CTy) :
    writeVal m b off (.ptr el) (.ptr pb poff) = (do
      let blk ← m.blocks b
      guard (Mem.isAligned blk off 8)
      m.writeBytes b off (Mem.encodePtr pb poff)) := by rfl

private theorem writeInteger (m : Mem) (b : BlockId) (off : Int64) (k : IntKind) (v : Val) :
    writeVal m b off (.int k) v = (do
      let blk ← m.blocks b
      guard (Mem.isAligned blk off k.align)
      let (_, iv) ← valAsInt? v
      m.writeBytes b off (Mem.encodeInt k (BitVec.ofInt k.bits iv))) := by rfl

attribute [local cbv_eval] writeStringPtr writeInteger

set_option maxRecDepth 8192 in
theorem commonQueries : Goal.commonQueries := by
  refine ⟨⟨fun _ => 0, fun _ => 0, fun _ => 0, 0, ?_⟩, ?_⟩
  · first | rfl | cbv
  intro gb sb str eb prog env m0 os0 init c hc
  have link := initProg_progOfTUs init
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl
  case inl =>
    exact statelessCall_of_constQuery (fn := commonTU_fn_ZSTD_versionNumber) (v := .int .u32 10600)
      (by rw [link.2.1]; rfl) (by rw [link.2.2.1]; rfl) rfl rfl rfl rfl rfl
      ⟨_, rfl⟩ ⟨_, rfl⟩ (by intros; rfl) (number_body prog)
  case inr.inl =>
    exact versionString_call (by rw [link.2.1]; rfl) (by rw [link.2.2.1]; rfl)
  case inr.inr.inl =>
    exact statelessCall_of_constQuery (fn := commonTU_fn_ZSTD_isDeterministicBuild) (v := .int .i32 1)
      (by rw [link.2.1]; rfl) (by rw [link.2.2.1]; rfl) rfl rfl rfl rfl rfl
      ⟨_, rfl⟩ ⟨_, rfl⟩ (by intros; rfl) (deterministic_body prog)
  case inr.inr.inr => exact errorFlag_call init

end Zstd.Proof

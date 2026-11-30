import Zlib.Proof.Gzread.Rd.Loop.Loop1

/-! # `gz_read` loop: reads and writes of the stack slot `n`; `n = (unsigned)-1; if (n > len) n = (unsigned)len;`
(`Zlib.Proof.GzreadRdLoop2`) -/

namespace Zlib.Proof.GzreadRd
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof Zlib.Proof.GzlibCore
set_option maxRecDepth 200000

/-- The stack slot of `n` is a live, writable, aligned 4-byte stack cell. -/
def GzrdSlotOK (m : Mem) (bid : BlockId) : Prop :=
  ∃ blk, m.blocks bid = some blk ∧ blk.perm = .rw ∧ blk.kind = .stack ∧
    Mem.isAligned blk 0 IntKind.u32.align = true ∧ Mem.inBounds blk 0 IntKind.u32.bytes = true

theorem gzrd_slot_write {m : Mem} {bid : BlockId} (hs : GzrdSlotOK m bid) (v : BitVec 32) :
    ∃ m', Sem.writeVal m bid 0 (.int .u32) (.int .u32 v) = some m' := by
  obtain ⟨blk, hb, hrw, _, hal, hin⟩ := hs
  exact writeVal_int_some (k := .u32) rfl rfl hb hrw hal hin rfl

theorem gzrd_nRead {prog : Prog} {cfg : PointerConfig} {contracts : ContractEnv} {gEnv : Env}
    {R : RegEnv} {m : Mem} {os : OSState} {bid : BlockId} {v : Val} {mv : List String}
    {K : Val → CTy → SymState → List String → List (BlockId × Int64 × Nat) → Prop}
    (hR : R.lookup "n" = none) (hb : ∃ blk, m.blocks bid = some blk)
    (hr : Sem.readVal prog.tags m bid 0 (.int .u32) = some v)
    (hk : K v (.int .u32) { regs := R, stack := [("n", bid, .int .u32)], mem := m, os := os } mv []) :
    vcExprR prog cfg contracts gEnv { regs := R, stack := [("n", bid, .int .u32)], mem := m, os := os } mv []
      (.var "n") K := by
  rw [vcExprR_var_mk, hR, vcVarCont_none]
  dsimp only [List.lookup, String.reduceBEq, ite_bool_true, ↓reduceIte, beq_self_eq_true]
  dsimp only [vcReadHeapPlace, CTy.unqual, isNonAggRvalTy]
  refine ⟨rfl, hb, fun p hp => absurd hp List.not_mem_nil, ?_⟩
  rw [hr]; exact hk

theorem gzrd_nWrite {prog : Prog} {cfg : PointerConfig} {contracts : ContractEnv} {gEnv : Env}
    {R : RegEnv} {m : Mem} {os : OSState} {bid : BlockId} {rhs : CExpr}
    {K : SymState → List String → List (BlockId × Int64 × Nat) → Prop}
    (hR : R.lookup "n" = none)
    (H : vcExprR prog cfg contracts gEnv { regs := R, stack := [("n", bid, .int .u32)], mem := m, os := os } [] [] rhs
      fun rval rty s2 mv2 mh2 =>
        vcAssignPlaceFinish prog cfg .eq s2 mv2 mh2 bid 0 (.int .u32) rval rty fun _ _ s3 mv3 mh3 => K s3 mv3 mh3) :
    vcExprDiscard prog cfg contracts gEnv { regs := R, stack := [("n", bid, .int .u32)], mem := m, os := os } [] []
      (.assign .eq (.var "n") rhs) K := by
  rw [vcExprDiscard_assign_var_mk, hR, vcDiscardAssignVarCont_none, vcExprL_var_mk]
  refine ⟨hR, ?_⟩
  dsimp only [List.lookup, String.reduceBEq, ite_bool_true, ↓reduceIte, beq_self_eq_true]
  simp only [show isAggTy (CTy.int IntKind.u32) = false from rfl, Bool.false_eq_true, ↓reduceIte]
  exact H

theorem gzrd_nFinish {prog : Prog} {cfg : PointerConfig} {R : RegEnv} {stk : Env} {m : Mem} {os : OSState}
    {mv : List String} {bid : BlockId}
    {v : BitVec 32} {K : Val → CTy → SymState → List String → List (BlockId × Int64 × Nat) → Prop}
    (hs : GzrdSlotOK m bid)
    (hk : ∀ m', Sem.writeVal m bid 0 (.int .u32) (.int .u32 v) = some m' →
      K (.int .u32 v) (.int .u32) { regs := R, stack := stk, mem := m', os := os } mv
        [(bid, 0, sizeofTy prog.tags (.int .u32))]) :
    vcAssignPlaceFinish prog cfg .eq { regs := R, stack := stk, mem := m, os := os } mv [] bid 0 (.int .u32)
      (.int .u32 v) (.int .u32) K := by
  obtain ⟨blk, hb, _⟩ := id hs
  dsimp only [vcAssignPlaceFinish, Sem.assignOpToBin?]
  refine ⟨⟨blk, hb⟩, fun p hp => absurd hp List.not_mem_nil, ?_⟩
  refine vcCast_u32 ⟨⟨_, rfl⟩, ?_⟩
  obtain ⟨m', hw⟩ := gzrd_slot_write hs v
  rw [hw]; exact hk m' hw

/-- The slot keeps its shape and reads back the written value. -/
theorem gzrd_slot_after_write {prog : Prog} {m m' : Mem} {bid : BlockId} {v : BitVec 32}
    (hs : GzrdSlotOK m bid) (hw : Sem.writeVal m bid 0 (.int .u32) (.int .u32 v) = some m') :
    GzrdSlotOK m' bid ∧ Sem.readVal prog.tags m' bid 0 (.int .u32) = some (.int .u32 v) ∧
      (∀ b, b ≠ bid → m'.blocks b = m.blocks b) ∧ m'.nextBlock = m.nextBlock := by
  obtain ⟨blk, hb, hrw, hk, hal, hin⟩ := hs
  obtain ⟨bs, _, hb'⟩ := writeVal_blocks_eq hb hw
  exact ⟨⟨_, hb', hrw, hk, hal, hin⟩, readVal_writeVal_same_int _ hb hw, fun b hne => writeVal_blocks_ne hw hne,
    writeVal_nextBlock hw⟩

end Zlib.Proof.GzreadRd

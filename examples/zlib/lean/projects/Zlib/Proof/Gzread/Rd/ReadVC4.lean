import Zlib.Proof.Gzread.Rd.ReadVC3

/-! # `gz_read`: `got = 0; err = 0;` (`Zlib.Proof.GzreadRdReadVC4`)

Remaining obligation after this segment: `GzrdReadLoopVC` (the `do … while (len && !err)` loop and the tail
`if (len && state->eof) state->past = 1; return got;`), at the explicit state
`{ regs := gzrdReadRegs gz bufPtr len (got := 0) (err := 0), stack := [("n", bid, u32)], mem := m2, os := os2 }`. -/

namespace Zlib.Proof.GzreadRd
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof Zlib.Proof.GzlibCore
set_option maxRecDepth 200000

/-- The loop and the tail of `gz_read`. -/
def GzrdReadLoopVC (prog : Prog) (strict : Bool) (contracts : ContractEnv) (gEnv : Env) (m0 : Mem)
    (os0 : OSState) (inv : SymState → Nat → SymState → Prop) (meas : SymState → Nat) (k : ContPost)
    (m : Mem) (os : OSState) (gw : GzWitness) (bufPtr : Val) (len : BitVec 64) : Prop :=
  len ≠ 0 →
  ∀ (bid : BlockId) (hle : m.nextBlock ≤ bid) (base : UInt64)
    (hba : base.toNat % max 1 (alignofTy prog.tags (.int .u32)) = 0)
    (hsz : max 1 (sizeofTy prog.tags (.int .u32)) < ptrDiffLimit) (hal : 0 < max 1 (alignofTy prog.tags (.int .u32)))
    (m2 : Mem) (os2 : OSState) (gw2 : GzWitness),
    GzrdSkipInv prog gEnv m0 os0
      (allocAt m bid hle (max 1 (sizeofTy prog.tags (.int .u32))) (max 1 (alignofTy prog.tags (.int .u32)))
        .rw .stack base (fun _ => .undef) hsz hal hba) os gw m2 os2 gw2 →
    readIntField? prog.tags m2 (.ptr gw.gzBid 0) "gz_state" "skip" = some 0 →
    vcStmtListGen strict prog zlibPointerConfig contracts gEnv gzrdLenTy (gzrdKBlk5 k)
      { regs := gzrdReadRegs gw.gzBid bufPtr len (.int .u64 0) (.int .i32 0), stack := [("n", bid, .int .u32)],
        mem := m2, os := os2 }
      ((gzrdReadBodyList inv meas).drop 7)

theorem gzrd_read_inits {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {strict : Bool} {contracts : ContractEnv} {inv : SymState → Nat → SymState → Prop} {meas : SymState → Nat}
    {k : ContPost} {m : Mem} {os : OSState} {gw : GzWitness} {bufPtr : Val} {len : BitVec 64}
    (H : GzrdReadLoopVC prog strict contracts gEnv m0 os0 inv meas k m os gw bufPtr len) :
    GzrdReadAfterSkipVC prog strict contracts gEnv m0 os0 inv meas k m os gw bufPtr len := by
  intro hne bid hle base hba hsz hal m2 os2 gw2 I hs0
  have H' := H hne bid hle base hba hsz hal m2 os2 gw2 I hs0
  clear H
  unfold gzrdReadBodyList at H' ⊢
  dsimp only [annotateCStmt, annotateCStmtAux, annotateCStmtListAux, gzrdReadCfg, gzreadTU_fn_gz_read] at H' ⊢
  simp only [↓reduceIte, List.drop] at H' ⊢
  -- `got = 0;`
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk, vcExprDiscard_assign_var_mk]
  dsimp only [RegEnv.lookup, List.lookup, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte]
  rw [vcDiscardAssignVarCont_some, vcExprR_lit_mk]
  refine ⟨List.not_mem_nil, rfl, ?_⟩
  dsimp only [RegEnv.lookup, List.lookup, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte]
  rw [vcDiscardAssignStepCont_some]
  refine ⟨rfl, ?_⟩
  dsimp only [Sem.assignOpToBin?]
  refine vcCast_int (k := .u64) rfl ⟨⟨_, rfl⟩, vcBindVal_int_intro ?_⟩
  dsimp only [RegEnv.set, List.map, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte]
  -- `err = 0;`
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk, vcExprDiscard_assign_var_mk]
  dsimp only [RegEnv.lookup, List.lookup, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte]
  rw [vcDiscardAssignVarCont_some, vcExprR_lit_mk]
  refine ⟨List.not_mem_nil, rfl, ?_⟩
  dsimp only [RegEnv.lookup, List.lookup, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte]
  rw [vcDiscardAssignStepCont_some]
  refine ⟨rfl, ?_⟩
  dsimp only [Sem.assignOpToBin?]
  refine vcCast_int (k := .i32) rfl ⟨⟨_, rfl⟩, vcBindVal_int_intro ?_⟩
  dsimp only [RegEnv.set, List.map, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte]
  exact H'

end Zlib.Proof.GzreadRd

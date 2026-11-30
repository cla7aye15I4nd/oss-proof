import Zlib.Proof.Gzwrite.Comp.VC4

/-! # `gz_comp`, segment 5: the compressed `do { ... } while (have);` loop (`Zlib.Proof.GzwriteCompLoop`)

The loop rule is discharged for an abstract iteration relation `IF` and loop invariant `LI`:
the body is a continuation hypothesis (`HB`) producing `IF`, and termination is the single isolated
hypothesis `HT` (a measure `μ` on the post-iteration state that decreases on every iteration with
`have ≠ 0`). -/

namespace Zlib.Proof
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzwrite Zlib.Proof.GzlibCore
set_option maxRecDepth 200000

/-- Registers inside the compressed loop. -/
abbrev gzCompRegsV (gz : BlockId) (flush : BitVec 32) (put hv writ ret : Val) : RegEnv :=
  [("strm", .ptr gz 136, gzwStrmTy), ("max", .int .u32 (BitVec.ofNat 32 (2 ^ 30)), .int .u32),
   ("put", put, .int .u32), ("have", hv, .int .u32), ("writ", writ, .int .i32),
   ("ret", ret, .int .i32), ("flush", .int .i32 flush, .int .i32), ("state", .ptr gz 0, gzwStateTy)]

theorem gzCompRegsRet_eq (gz : BlockId) (flush : BitVec 32) :
    gzCompRegsRet gz flush = gzCompRegsV gz flush .undef .undef .undef (.int .i32 0) := by
  unfold gzCompRegsRet gzCompRegs; simp [RegEnv.set]

theorem gzCompRegsRet_inj {gz gz' : BlockId} {flush flush' : BitVec 32}
    (he : gzCompRegsRet gz flush = gzCompRegsRet gz' flush') : gz = gz' ∧ flush = flush' := by
  rw [gzCompRegsRet_eq, gzCompRegsRet_eq] at he
  simp only [gzCompRegsV, List.cons.injEq, Prod.mk.injEq, Val.ptr.injEq] at he
  refine ⟨he.1.2.1.1, ?_⟩
  have h7 := he.2.2.2.2.2.2.1.2.1
  cases h7; rfl

/-- A per-`gz_state` measure read through the `state` register. -/
def gzStateMeas (μ : BlockId → BitVec 32 → Mem → OSState → Nat) (s : SymState) : Nat :=
  match s.regs.lookup "state", s.regs.lookup "flush" with
  | some (.ptr g _, _), some (.int .i32 f, _) => μ g f s.mem s.os
  | _, _ => 0

/-- The compressed-loop invariant, parametric in a relation `LI` from the loop-entry state. -/
def gzCompLoopInv (LI : BlockId → BitVec 32 → Mem → OSState → Mem → OSState → Prop)
    (μ : BlockId → BitVec 32 → Mem → OSState → Nat) : SymState → Nat → SymState → Prop := fun s0 n s =>
  ∀ gz flush, s0.regs = gzCompRegsRet gz flush → n = μ gz flush s.mem s.os ∧ s.stack = [] ∧
    ∃ (put hv writ : Val) (r : BitVec 32), s.regs = gzCompRegsV gz flush put hv writ (.int .i32 r) ∧
      LI gz flush s0.mem s0.os s.mem s.os

def gzCompLoopAnn (LI : BlockId → BitVec 32 → Mem → OSState → Mem → OSState → Prop)
    (μ : BlockId → BitVec 32 → Mem → OSState → Nat) : LoopAnn := ⟨gzCompLoopInv LI μ, gzStateMeas μ⟩

/-- The compressed-loop body. -/
def gzCompIterBody (cfg : AnnConfig) : AnnStmt :=
  match (gzCompBodyList cfg).drop 7 with
  | AnnStmt.doWhileLoop b _ _ _ :: _ => b
  | _ => .nop

theorem gzComp_loop {prog : Prog} {gEnv : Env} {cfg : AnnConfig} (hjoins : ∀ i, cfg.joins i = none)
    (hgl : ∀ i, cfg.gotoLoops i = none)
    {LI : BlockId → BitVec 32 → Mem → OSState → Mem → OSState → Prop} {μ : BlockId → BitVec 32 → Mem → OSState → Nat}
    {IF : BlockId → BitVec 32 → Mem → OSState → Mem → OSState → BitVec 32 → Prop}
    (hl1 : cfg.loops 1 = some (gzCompLoopAnn LI μ))
    {contracts : ContractEnv} {K : ContPost} {gz : BlockId} {flush : BitVec 32} {mm : Mem} {osm : OSState}
    (hrefl : LI gz flush mm osm mm osm)
    (HB : ∀ m os put hv writ (ret : BitVec 32), LI gz flush mm osm m os → ∀ kk : ContPost, kk.onReturn = K.onReturn →
      (∀ m' os' put' (hv' : BitVec 32) writ' (ret' : BitVec 32), IF gz flush m os m' os' hv' → LI gz flush mm osm m' os' →
        kk.normal { regs := (gzCompRegsV gz flush put' (.int .u32 hv') writ' (.int .i32 ret')), stack := [],
                    mem := m', os := os' }) →
      vcStmtGen true prog zlibPointerConfig contracts gEnv (.int .i32) kk
        { regs := (gzCompRegsV gz flush put hv writ (.int .i32 ret)), stack := [], mem := m, os := os }
        (gzCompIterBody cfg))
    (HT : ∀ m os m' os' (hv : BitVec 32), LI gz flush mm osm m os → IF gz flush m os m' os' hv → hv ≠ 0 →
      μ gz flush m' os' < μ gz flush m os)
    (HX : ∀ m' os' put writ (ret : BitVec 32), LI gz flush mm osm m' os' →
      vcStmtListGen true prog zlibPointerConfig contracts gEnv (.int .i32) K
        { regs := (gzCompRegsV gz flush put (.int .u32 0) writ (.int .i32 ret)), stack := [], mem := m', os := os' }
        ((gzCompBodyList cfg).drop 8)) :
    vcStmtListGen true prog zlibPointerConfig contracts gEnv (.int .i32) K
      { regs := gzCompRegsRet gz flush, stack := [], mem := mm, os := osm } ((gzCompBodyList cfg).drop 7) := by
  unfold gzCompIterBody at HB
  unfold gzCompBodyList at HB HX ⊢
  dsimp only [gzwriteTU_fn_gz_comp, annotateCStmt, annotateCStmtAux, annotateCStmtListAux] at HB HX ⊢
  simp only [List.drop, hjoins, hgl, hl1] at HB HX ⊢
  rw [vcStmtListGen_cons_mk, vcStmtGen_doWhileLoop_mk]
  simp only [gzCompLoopAnn, ↓reduceIte]
  refine ⟨fun gz' flush' he => ?_, ?_⟩
  · obtain ⟨rfl, rfl⟩ := gzCompRegsRet_inj he
    exact ⟨rfl, rfl, _, _, _, _, gzCompRegsRet_eq _ _, hrefl⟩
  intro n s1 hinv
  obtain ⟨r1, st1, m1, os1⟩ := s1
  obtain ⟨hn, hst, put, hv, writ, ret, hr, hli⟩ := hinv gz flush rfl
  dsimp only at hn hst hr hli
  subst hst hr
  refine HB m1 os1 put hv writ ret hli _ rfl (fun m' os' put' hv' writ' ret' hif hli' => ?_)
  dsimp only
  rw [vcExprR_var_mk]
  dsimp only [RegEnv.lookup, List.lookup, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte, gzCompRegsV]
  rw [vcVarCont_some]
  refine ⟨rfl, List.not_mem_nil, Val.noConfusion, ?_⟩
  by_cases h0 : hv' = 0
  · subst h0
    refine vcBranch_int_eq_zero rfl ?_
    exact HX m' os' put' writ' ret' hli'
  · refine vcBranch_int_ne_zero h0 ⟨?_, fun gz' flush' he => ?_⟩
    · rw [hn]; exact HT m1 os1 m' os' hv' hli hif h0
    · obtain ⟨rfl, rfl⟩ := gzCompRegsRet_inj he
      exact ⟨rfl, rfl, _, _, _, _, rfl, hli'⟩

end Zlib.Proof

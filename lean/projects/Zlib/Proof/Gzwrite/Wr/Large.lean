import Zlib.Proof.Gzwrite.Wr.Small

/-! # `gz_write`, large-write branch: the `do { … } while (len)` loop rule (`Zlib.Proof.GzwriteWrLarge`)

The `else` block is `[if (avail_in && gz_comp(state, Z_NO_FLUSH) == -1) return 0;  next_in = buf;
do { … } while (len);  next_in = state->in;]` (`gzwwLargeList`).  Loop annotation `gzwwLargeAnn P` (head relation as
in the small branch; `buf` fixed, `ret` arbitrary), measure the `len` register.  `gzww_large_loop`: the list from the
`do` onwards, from `P`'s reflexivity, one iteration (`HB`: back edge with `len ≠ 0 → len' < len`) and the statement
after the loop at `len = 0` (`HX`). -/

namespace Zlib.Proof.GzwriteWr
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzwrite Zlib.Proof Zlib.Proof.GzlibCore
set_option maxRecDepth 200000

def gzwwLargeInv (P : GzwwHeadRel) : SymState → Nat → SymState → Prop := fun s0 n s =>
  ∀ gz b0 put rm rt0, s0.regs = gzwwRegs gz b0 put put rm rt0 →
    n = gzwwLenMeas s ∧ s.stack = [] ∧
      ∃ l rt, s.regs = gzwwRegs gz b0 l put rm rt ∧ P gz b0 put s0.mem s0.os b0 l s.mem s.os

def gzwwLargeAnn (P : GzwwHeadRel) : LoopAnn := ⟨gzwwLargeInv P, gzwwLenMeas⟩

/-- The statements of the `else` block. -/
def gzwwLargeList (L : Nat → Option LoopAnn) : List AnnStmt :=
  match gzwwLarge L with
  | .block ss => ss
  | _ => []

/-- The `do … while (len)` body. -/
def gzwwLargeBody (L : Nat → Option LoopAnn) : AnnStmt :=
  match (gzwwLargeList L).drop 2 with
  | .doWhileLoop b _ _ _ :: _ => b
  | _ => .nop

theorem gzww_large_loop {prog : Prog} {contracts : ContractEnv}
    {L : Nat → Option LoopAnn} {P : GzwwHeadRel} (hl1 : L 1 = some (gzwwLargeAnn P))
    {gz : BlockId} {bufPtr : Val} {len : BitVec 64} {m2 : Mem} {os2 : OSState} {roomV rt0 : Val} {k : ContPost}
    (hrefl : P gz bufPtr len m2 os2 bufPtr len m2 os2)
    (HB : ∀ l rt mm oss, P gz bufPtr len m2 os2 bufPtr l mm oss → ∀ kk : ContPost, kk.onReturn = k.onReturn →
      (∀ l' rt' m' os', P gz bufPtr len m2 os2 bufPtr l' m' os' → (l' ≠ 0 → l'.toNat < l.toNat) →
        kk.normal { regs := gzwwRegs gz bufPtr l' len roomV rt', stack := [], mem := m', os := os' }) →
      vcStmtGen true prog zlibPointerConfig contracts prog.globalEnv (.typedef "z_size_t" (.int .u64)) kk
        { regs := gzwwRegs gz bufPtr l len roomV rt, stack := [], mem := mm, os := oss } (gzwwLargeBody L))
    (HX : ∀ rt m' os', P gz bufPtr len m2 os2 bufPtr 0 m' os' →
      vcStmtListGen true prog zlibPointerConfig contracts prog.globalEnv (.typedef "z_size_t" (.int .u64)) k
        { regs := gzwwRegs gz bufPtr 0 len roomV rt, stack := [], mem := m', os := os' } ((gzwwLargeList L).drop 3)) :
    vcStmtListGen true prog zlibPointerConfig contracts prog.globalEnv (.typedef "z_size_t" (.int .u64)) k
      { regs := gzwwRegs gz bufPtr len len roomV rt0, stack := [], mem := m2, os := os2 }
      ((gzwwLargeList L).drop 2) := by
  unfold gzwwLargeBody at HB
  unfold gzwwLargeList gzwwLarge at HB HX ⊢
  dsimp only [gzwwRest6, gzwwCfg, gzwriteTU_fn_gz_write, annotateCStmt, annotateCStmtAux, annotateCStmtListAux,
    List.drop] at HB HX ⊢
  simp only [hl1, Nat.zero_add] at HB HX ⊢
  rw [vcStmtListGen_cons_mk, vcStmtGen_doWhileLoop_mk]
  simp only [gzwwLargeAnn, ↓reduceIte]
  refine ⟨fun gz' b0 put rm rt' he => ?_, ?_⟩
  · obtain ⟨rfl, rfl, rfl, -, rfl, -⟩ := gzwwRegs_inj he
    exact ⟨rfl, rfl, _, _, rfl, hrefl⟩
  intro n s1 hinv
  obtain ⟨r1, st1, m1, os1⟩ := s1
  obtain ⟨hn, hst, l, rt, hr, hP⟩ := hinv gz bufPtr len roomV rt0 rfl
  dsimp only at hn hst hr hP
  subst hst hr
  refine HB l rt m1 os1 hP _ rfl (fun l' rt' m' os' hP' hlt => ?_)
  dsimp only
  rw [vcExprR_var_mk]
  dsimp only [RegEnv.lookup, List.lookup, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte]
  rw [vcVarCont_some]
  refine ⟨rfl, List.not_mem_nil, Val.noConfusion, ?_⟩
  by_cases h0 : l' = 0
  · subst h0
    exact vcBranch_int_eq_zero rfl (HX rt' m' os' hP')
  · refine vcBranch_int_ne_zero h0 ⟨?_, fun gz' b0 put rm rt'' he => ?_⟩
    · rw [hn]; exact hlt h0
    · obtain ⟨rfl, rfl, rfl, -, rfl, -⟩ := gzwwRegs_inj he
      exact ⟨rfl, rfl, _, _, rfl, hP'⟩

end Zlib.Proof.GzwriteWr

import C99.Spec
import C99.Proof.Mem
import VCGen.State

/-!
# Read-only string literal results

Generic memory facts for the RO global blocks synthesized by `vcStrLit`.
-/

namespace VCGen

open C99 Machine C99.Sem C99.Spec C99.Proof

/-- Allocating a C string literal at an arbitrary fresh-enough block yields a terminated CString
and extends memory only with read-only global storage. -/
theorem allocAt_strLit_cString {m : Mem} {bid : BlockId} (hle : m.nextBlock ≤ bid)
    {base : UInt64} {str : String}
    (hsz : str.utf8ByteSize + 1 < ptrDiffLimit)
    (hnonnul : ∀ i < str.utf8ByteSize, (str.toUTF8[i]?).getD 0 ≠ 0)
    (hend : (str.toUTF8[str.utf8ByteSize]?).getD 0 = 0) :
    let m' := allocAt m bid hle (str.utf8ByteSize + 1) 1 .ro .global base
      (fun i => .byte ((str.toUTF8[i]?).getD 0)) hsz (by decide) (Nat.mod_one _)
    ROExt m m' ∧ CString m' (.ptr bid 0) := by
  intro m'
  have hro : ROExt m m' := by
    refine ⟨Nat.le_trans hle (Nat.le_succ bid), ?_, ?_⟩
    · intro b hb
      exact allocAt_blocks_ne _ _ _ _ _ _ _ _ _ _ _ _
        (Nat.ne_of_lt (Nat.lt_of_lt_of_le hb hle))
    · intro b blk hge hs
      by_cases heq : b = bid
      · subst b
        rw [allocAt_blocks_eq] at hs
        cases hs
        exact ⟨rfl, rfl⟩
      · rw [allocAt_blocks_ne _ _ _ _ _ _ _ _ _ _ _ _ heq, m.fresh b hge] at hs
        cases hs
  have hstr : m'.strlenAt bid 0 = some str.utf8ByteSize := by
    let p := m.alloc (str.utf8ByteSize + 1) 1 .ro .global base
      (fun i => .byte ((str.toUTF8[i]?).getD 0)) hsz (by decide) (Nat.mod_one _)
    have hstr0 : p.2.strlenAt p.1 0 = some str.utf8ByteSize :=
      strlenAt_alloc_strLit hsz rfl hnonnul hend
    have hblks_eq : p.2.blocks p.1 = m'.blocks bid := by
      change p.2.blocks m.nextBlock = m'.blocks bid
      rw [alloc_blocks_eq, allocAt_blocks_eq]
    unfold Mem.strlenAt at hstr0 ⊢
    rw [← hblks_eq]
    exact hstr0
  exact ⟨hro, ⟨bid, 0, str.utf8ByteSize, rfl, hstr⟩⟩

end VCGen

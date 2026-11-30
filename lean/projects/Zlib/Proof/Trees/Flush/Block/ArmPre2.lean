import Zlib.Proof.Trees.Flush.Block.ArmPre

/-!
# `_tr_flush_block`: `tfb_armPre_pos` (`Zlib.Proof.TreesFlushBlockArmPre2`)
-/

namespace Zlib.Proof.TreesFlushBlock

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Trees Zlib.Proof Zlib.Proof.TreesCore
  Zlib.Proof.TreesBuild Zlib.Proof.TreesBitlenSetup Zlib.Proof.TreesBuildTreeSetup

/-- Sentinel / max-code bookkeeping for the `build_bl_tree` modification predicate. -/
theorem tfb_blMod_stMod {maxL maxD : Nat} (i : Nat) (hL : maxL < 286 ∨ 1440 ≤ maxL)
    (hD : maxD < 30 ∨ 1440 ≤ maxD) (hi : TreesBlTree.BuildBlTreeModByte maxL maxD i) : TfbStMod i := by
  dsimp only [TreesBlTree.BuildBlTreeModByte, BuildTreeModByte, TreeKind.treeOff, TreeKind.treeCap,
    TreeKind.elems, TreeKind.descOff] at hi
  unfold TfbStMod
  omega

theorem tfb_btMod_stMod (i : Nat) (tk : TreeKind) (htk : tk = .lit ∨ tk = .dist) (hi : BuildTreeModByte tk i) :
    TfbStMod i := by
  rcases htk with rfl | rfl <;>
  · dsimp only [BuildTreeModByte, TreeKind.treeOff, TreeKind.treeCap, TreeKind.elems, TreeKind.descOff] at hi
    unfold TfbStMod
    omega

/-- The max code read back by `build_bl_tree` is either the one written by `build_tree` or huge. -/
theorem tfb_maxCode_eq {maxC maxC' : Nat} (hlt : maxC < 2 ^ 31)
    (heq : BitVec.ofInt IntKind.i32.bits (maxC' : Int) = BitVec.ofInt IntKind.i32.bits (maxC : Int)) :
    maxC' = maxC ∨ 2 ^ 31 ≤ maxC' := by
  rcases Nat.lt_or_ge maxC' (2 ^ 31) with h' | h'
  · left
    have := congrArg BitVec.toInt heq
    rw [bv32_ti_ofNat h', bv32_ti_ofNat hlt] at this
    omega
  · exact Or.inr h'

end Zlib.Proof.TreesFlushBlock

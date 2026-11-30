import Zlib.Proof.Gzread.Dc.OblC
import Zlib.Proof.Gzread.Look.OomPre
import Zlib.Proof.Gzread.Load.Post15

/-! # `gz_decomp`: `gz_error` calls with a string literal, precondition discharged (`Zlib.Proof.GzreadDcErr`) -/

namespace Zlib.Proof.GzreadDc
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof Zlib.Proof.GzlibCore
  Zlib.Proof.Gzread
set_option maxRecDepth 200000

theorem gzd_strAlloc {str : String} (hnonnul : ∀ i < str.utf8ByteSize, (str.toUTF8[i]?).getD 0 ≠ 0)
    (hend : (str.toUTF8[str.utf8ByteSize]?).getD 0 = 0) {m : Mem} {bid : BlockId} (hle : m.nextBlock ≤ bid)
    {base : UInt64} (hsz : str.utf8ByteSize + 1 < ptrDiffLimit) :
    let m' := allocAt m bid hle (str.utf8ByteSize + 1) 1 .ro .global base
      (fun i => .byte ((str.toUTF8[i]?).getD 0)) hsz (by decide) (Nat.mod_one _)
    ROExt m m' ∧ OptCString m' (.ptr bid 0) := by
  intro m'
  let blk : Block := ⟨str.utf8ByteSize + 1, 1, .ro, .global, base,
    fun i => .byte ((str.toUTF8[i]?).getD 0), hsz, by decide, Nat.mod_one _⟩
  have hblk : m'.blocks bid = some blk := allocAt_blocks_eq m bid hle _ _ _ _ _ _ _ _ _
  have hro : ROExt m m' := by
    refine ⟨Nat.le_trans hle (Nat.le_succ _), ?_, ?_⟩
    · intro b hb
      exact allocAt_blocks_ne _ _ _ _ _ _ _ _ _ _ _ _ (Nat.ne_of_lt (Nat.lt_of_lt_of_le hb hle))
    · intro b blk' hge hs
      by_cases heq : b = bid
      · subst b; rw [hblk] at hs; cases hs; exact ⟨rfl, rfl⟩
      · rw [allocAt_blocks_ne _ _ _ _ _ _ _ _ _ _ _ _ heq, m.fresh b hge] at hs; cases hs
  have hstr : m'.strlenAt bid 0 = some str.utf8ByteSize := by
    let p := m.alloc (str.utf8ByteSize + 1) 1 .ro .global base
      (fun i => .byte ((str.toUTF8[i]?).getD 0)) hsz (by decide) (Nat.mod_one _)
    have hstr0 : p.2.strlenAt p.1 0 = some str.utf8ByteSize :=
      strlenAt_alloc_strLit hsz rfl hnonnul hend
    have hblks_eq : p.2.blocks p.1 = m'.blocks bid := by
      change p.2.blocks m.nextBlock = m'.blocks bid
      rw [alloc_blocks_eq, hblk]
    unfold Mem.strlenAt at hstr0 ⊢
    rw [← hblks_eq]
    exact hstr0
  exact ⟨hro, Or.inr ⟨bid, 0, _, rfl, hstr⟩⟩


/-- `GzdErrCall` for the iteration context: the precondition from the step precondition; only the
continuation after `gz_error` (`GzErrorCorePost`) remains. -/
theorem gzd_errCall_of {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0)
    (userExt : ExtHandler)
    (A : FrozenCallSafeSpec prog zlibPointerConfig (zlibExt userExt) gzreadTU_fn_gz_avail
      (GzAvailPre prog gEnv m0 os0) (FrozenGzAvailPostE prog gEnv m0 os0))
    (Inf : FrozenCallSafeSpec prog zlibPointerConfig (zlibExt userExt) Zlib.Inflate.inflateTU_fn_inflate
      (InflatePre prog gEnv m0 os0) (GzrInflatePostL prog gEnv m0 os0))
    {strict : Bool} {m : Mem} {os : OSState} {gz : BlockId} {had n : Nat} {m1 : Mem} {os1 : OSState}
    {gw : GzWitness} {k : Int} {str : String} {Q : Mem → OSState → Prop}
    (hb : strict = true → os1.readBudget.isSome = true) (hstep : GzReadStepPre prog gEnv m0 os0 m1 os1 gw)
    (hnonnul : ∀ i < str.utf8ByteSize, (str.toUTF8[i]?).getD 0 ≠ 0)
    (hend : (str.toUTF8[str.utf8ByteSize]?).getD 0 = 0)
    (HQ : ∀ (hsz : str.utf8ByteSize + 1 < ptrDiffLimit) (sb : BlockId) (hle : m1.nextBlock ≤ sb) (base : UInt64)
      rv m'' os'', GzErrorCorePost prog gEnv m0 os0 (allocAt m1 sb hle (str.utf8ByteSize + 1) 1 .ro .global base
          (fun i => .byte ((str.toUTF8[i]?).getD 0)) hsz (by decide) (Nat.mod_one _)) os1
        [.ptr gw.gzBid 0, .int .i32 (BitVec.ofInt 32 (-k)), .ptr sb 0] rv m'' os'' → Q m'' os'') :
    GzdErrCall (gzdCtxOf h userExt A Inf strict m os gz had n).cE m1 os1 gw.gzBid k str Q := by
  intro hsz sb hle base
  obtain ⟨hro, hcs⟩ := gzd_strAlloc hnonnul hend (base := base) hle hsz
  refine ⟨gzd_ctx_errPre h userExt A Inf hb
    (gzErrorCorePre_after_strLit (gzErrorCorePre_of_inv _ hstep.1 hstep.2.1 hstep.2.2.2.1) hro
      (m1.fresh sb hle) hcs), fun rv m'' os'' hpo => HQ hsz sb hle base rv m'' os'' ?_⟩
  exact gzd_ctx_errPost h userExt A Inf hpo

/-- The four literals of `gz_decomp` satisfy the C-string side conditions. -/
theorem gzd_lits_ok :
    ((∀ i < gzdEofStr.utf8ByteSize, (gzdEofStr.toUTF8[i]?).getD 0 ≠ 0) ∧
      (gzdEofStr.toUTF8[gzdEofStr.utf8ByteSize]?).getD 0 = 0) ∧
    ((∀ i < gzdCorruptStr.utf8ByteSize, (gzdCorruptStr.toUTF8[i]?).getD 0 ≠ 0) ∧
      (gzdCorruptStr.toUTF8[gzdCorruptStr.utf8ByteSize]?).getD 0 = 0) ∧
    ((∀ i < gzdOomStr.utf8ByteSize, (gzdOomStr.toUTF8[i]?).getD 0 ≠ 0) ∧
      (gzdOomStr.toUTF8[gzdOomStr.utf8ByteSize]?).getD 0 = 0) ∧
    ((∀ i < gzdDataStr.utf8ByteSize, (gzdDataStr.toUTF8[i]?).getD 0 ≠ 0) ∧
      (gzdDataStr.toUTF8[gzdDataStr.utf8ByteSize]?).getD 0 = 0) := by
  decide

end Zlib.Proof.GzreadDc

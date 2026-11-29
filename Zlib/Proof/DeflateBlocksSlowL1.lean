import Zlib.Proof.DeflateBlocksSlowPrevLoop5b

/-! # `deflate_slow`: the A2-narrowed lazy facts discharged (`Zlib.Proof.DeflateBlocksSlowL1`)

* `dbL1_slowBreakPl_holds`: at a loop break (`lookahead = 0`) `match_available = 1 → prev_length < 3`:
  the loop extra's C2 (`ma = 1 ∧ pl ≥ 3 → pl < ml`) and the frozen `3 ≤ ml → ml ≤ lookahead + 1`.
* `dbL1_elseBranch_holds`: the else arm's `pl ≥ 3 → pl < ml6`, now recorded in `dbG2_SlowElseChainW`
  from the negated previous-match test.
-/

namespace Zlib.Proof

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate

private theorem dbL1_blk_of_read {tags : TypeEnv} {m : Mem} {b : BlockId} {off : Int64} {v : Val}
    (h : Sem.readVal tags m b off (.int .u32) = some v) : ∃ blk, m.blocks b = some blk := by
  cases hb : m.blocks b with
  | none => simp [Sem.readVal, hb, CTy.unqual, CTy.intKind?] at h
  | some blk => exact ⟨blk, rfl⟩

theorem dbL1_slowBreakPl_holds {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} :
    dbA2_SlowBreakPl prog gEnv m0 os0 := by
  intro s0 s2 hb stBid hs hma pl hpl
  obtain ⟨_, _, _, stB, flush, sbB, soffB, hl1, _, hpre, _, hlk0, _⟩ := hb
  rw [hs] at hl1
  simp only [Option.some.injEq, Prod.mk.injEq, Val.ptr.injEq, and_true] at hl1
  subst hl1
  rcases hpre with ⟨⟨⟨_, sPtr, flp, strmPtr, sb, soff, dw, nI, nO, aI, aO, hargs, hsp, hstrmp, _, _,
      _, hinv, ⟨st, hst, _⟩, _⟩, _⟩, stB3, fl3, hargs3, hx, hM22⟩
  subst hsp hstrmp
  have hst' : stBid = dw.stBid := by
    simp only [List.cons.injEq, Val.ptr.injEq, and_true] at hargs; exact hargs.1
  subst hst'
  have e3 := (List.cons.inj hargs3).1
  injection e3 with e3a _
  subst e3a
  rcases Nat.lt_or_ge pl 3 with hlt | hge
  · exact hlt
  exfalso
  rcases hinv with ⟨hcore, ⟨_, _, hmatch⟩, _, _⟩
  rcases hcore.2.2.2.2.2.2.2.2.2.2.2.2.1 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    bsS, mlS, _, maS, ssS, _, lkS, _, _, _, _, _, insS, _, _, _,
    q1, q2, _, q4, q5, _, q7, _, _, _, _, _, q13, _⟩
  rcases hcore.2.2.2.2.2.2.2.2.2.2.2.1 with ⟨_, _, lastFlush, level, strategy, _, _, _, r3, r5, _, _, r6, _, _⟩
  rcases hcore.2.2.2.2.2.2.2.2.2.2.2.2.2.1 with ⟨_, _, _, _, sn0, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    hsn0, _⟩
  have hm3 := (hmatch mlS maS lkS level strategy lastFlush bsS ssS insS q2 q4 q7 r5 r6 r3 q1 q5 q13).1
  have elk : lkS = 0 := Option.some.inj (q7.symm.trans hlk0)
  have hc2 := (hx.2.2.2.2 sn0 ssS bsS 1 pl st lastFlush hsn0 q5 q1 hma hpl hst r3).2.2.2.2.2.2.1 rfl hge mlS q2
  have := (hm3 (by omega)).2
  omega

/-- `deflate_slow` with the A2 break fact discharged (the else-arm fact is now recorded in the chain);
remaining narrowed: the entry I2 bound. -/
noncomputable def dbL1_deflateSlowSpec0 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (hLmEff : DeflateBlocks.dbM18_LmByteEffect prog gEnv m0 os0)
    (hDist : dbG4_DistClause prog gEnv m0 os0)
    (hEntry : dbK2_LoopEntryObl prog gEnv m0 os0)
    (hFl : dbH2_PrevFlushVCS prog gEnv m0 os0 userExt (fillWindowSpec2_closed h userExt)
      (trFlushBlockSpecF_closed0 h userExt) (flushPendingSpec h userExt) (longestMatchSpec2 h userExt))
    (hMa : dbP6_SlowMaArmVCS prog gEnv m0 os0 userExt (fillWindowSpec2_closed h userExt)
      (trFlushBlockSpecF_closed0 h userExt) (flushPendingSpec h userExt) (longestMatchSpec2 h userExt)
      (dbH2_insInv prog) (dbH2_insMeas prog.tags))
    (hLv : dbG6_SlowLevelClause prog gEnv m0 os0)
    (hI2 : dbG6_ElseI2Slack prog gEnv m0 os0)
    (hEI : dbA2_SlowEntryI2 prog gEnv m0 os0) :
    FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) deflateTU_fn_deflate_slow
      (dbTF_SlowPreOld prog gEnv m0 os0) (dbA1_FrozenBlockPostO prog gEnv m0 os0) :=
  dbA2_deflateSlowSpec h userExt hLmEff hDist hEntry hFl hMa hLv hI2 ⟨dbL1_slowBreakPl_holds, hEI⟩

end Zlib.Proof

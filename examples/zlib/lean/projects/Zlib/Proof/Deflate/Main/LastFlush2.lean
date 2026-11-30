import Zlib.Proof.Deflate.Main.LastFlush
import Zlib.Proof.Deflate.Main.LastFlushInv

/-!
# `deflate()` segment 2a′ (`Zlib.Proof.DeflateMainLastFlush2`): `DeflateStateInv` after the
`last_flush` write
-/

namespace Zlib.Proof

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate

/-- Named hypothesis (segments 2b–5): as `DM3Tail`, with `DeflateStateInv` at the new memory. -/
def DM3Tail' {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (B : DeflateBlockFns prog gEnv m0 os0 userExt) : Prop :=
  ∀ (m mc m3 : Mem) (os : OSState) (sb : BlockId) (soff : Int64) (flush : BitVec IntKind.i32.bits)
    (st : BlockId) (lf : Int),
    DeflatePre prog gEnv m0 os0 m os [.ptr sb soff, .int .i32 flush] →
    DMExtra prog gEnv m0 m [.ptr sb soff, .int .i32 flush] →
    0 ≤ flush.toInt → flush.toInt ≤ 5 →
    MemBlocksUnchanged m mc → LibGlobalsOk prog gEnv m0 os0 mc os →
    readField? prog.tags m (.ptr sb soff) "z_stream_s" "state" = some (.ptr st 0) →
    readField? prog.tags m (.ptr sb soff) "z_stream_s" "next_out" ≠ some .null →
    readNatField? prog.tags m (.ptr sb soff) "z_stream_s" "avail_out" ≠ some 0 →
    readIntField? prog.tags m (.ptr st 0) "internal_state" "last_flush" = some lf →
    MemMutRange mc m3 st 76 80 →
    readField? prog.tags m3 (.ptr st 0) "internal_state" "last_flush" = some (.int .i32 flush) →
    ∀ dw, dw.stBid = st → DeflateStateInv prog.tags gEnv m (.ptr sb soff) dw →
    DeflateStateInv prog.tags gEnv m3 (.ptr sb soff) dw →
    vcStmtListGen true prog zlibPointerConfig (deflateMainSpecs h userExt B).toContracts gEnv (.int .i32)
      (dmKBC prog gEnv m0 os0 m os [.ptr sb soff, .int .i32 flush])
      { regs := dmRegs3 sb soff flush st (BitVec.ofInt IntKind.i32.bits lf), stack := [], mem := m3, os := os }
      (dmStmts.drop 8)

theorem dm3Tail_of {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (B : DeflateBlockFns prog gEnv m0 os0 userExt) (ht : DM3Tail' h userExt B) : DM3Tail h userExt B := by
  intro m mc m3 os sb soff flush st lf hpre hx f1 f2 hmu hlibc hst hno hao hlf hmut hrd
  have hpre0 := hpre
  obtain ⟨_, sp, fl, hargs, hstx⟩ := hpre
  injection hargs with e1 _
  rcases hstx with hbad | ⟨sb', soff', dw, nI, nO, aI, aO, owned, hd, hpt, htc, hinv, _, _, _, _, _, _, _,
    hsbo, hfr, _⟩
  · subst hbad; cases e1
  subst hpt; injection e1 with e1 e2; subst e1 e2
  have est : dw.stBid = st := by
    have := hinv.1.2.2.1; rw [hst] at this; injection this with this; injection this with this; exact this.symm
  subst est
  have hinvc := Zlib.Proof.TreesCore.deflateStateInv_congr_all hmu.2 hinv
  have hne : dw.stBid ≠ os.errnoBlk := by
    rw [hlibc.2.2.errnoBlkEq]; exact (hfr dw.stBid (by simp [DeflateWitness.ownedList])).2
  have hrd' : readIntField? prog.tags m3 (.ptr dw.stBid 0) "internal_state" "last_flush" = some flush.toInt := by
    unfold readIntField?; rw [hrd]; rfl
  have hfl2 : flush.toInt ≠ -2 := by omega
  exact ht m mc m3 os sb soff flush dw.stBid lf hpre0 hx f1 f2 hmu hlibc hst hno hao hlf hmut hrd dw rfl hinv
    (dm_inv_after_lastFlush h hinvc hsbo hne hmut hrd' hfl2)

end Zlib.Proof

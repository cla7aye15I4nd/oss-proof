import Zlib.Proof.DeflateMainDBXE

/-!
# `deflate()` — gap fields discharged by the spec pass, phase 1 (`Zlib.Proof.DeflateMainGapsP1`)

`lfRange` (I10), `symRestPre` (I5 of `DeflatePre`'s rest predicate), `symRestBlk` (I5 of the block post's rest
predicate), `m11` / `gapM11` (`DeflateHeadHorizon` in the invariant).
-/

namespace Zlib.Proof.DeflateMain

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate Zlib.Proof

/-- `dmM11HeadClause` from the invariant's `DeflateHeadHorizon`. -/
theorem dm_m11_of_inv {tags : TypeEnv} {gEnv : Env} {m : Mem} {strm : Val} {dw : DeflateWitness}
    (hinv : DeflateStateInv tags gEnv m strm dw) {lvl : Int} {mt : Nat}
    (hl : readIntField? tags m (.ptr dw.stBid 0) "internal_state" "level" = some lvl)
    (hm : readNatField? tags m (.ptr dw.stBid 0) "internal_state" "matches" = some mt) (hc : lvl ≠ 0 ∨ mt = 0) :
    dmM11HeadClause tags m dw := by
  intro ss look hsize r1 r2 r3
  obtain ⟨_, ws, _, _, _, rws, _⟩ := hinv.1.2.2.2.2.2.2.2.2.2.2.2.2.1
  exact (hinv.2.2.1.2 lvl mt hsize ws ss look hl hm r3 rws r1 r2).1 hc

theorem dm_lfRange_proved {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} :
    ∀ m os args, DeflatePre prog gEnv m0 os0 m os args →
    ∀ sb soff (flush : BitVec IntKind.i32.bits) dw, args = [.ptr sb soff, .int .i32 flush] →
    DeflateStateInv prog.tags gEnv m (.ptr sb soff) dw →
    ∀ lf, readIntField? prog.tags m (.ptr dw.stBid 0) "internal_state" "last_flush" = some lf → -2 ≤ lf ∧ lf ≤ 5 := by
  intro m os args hpre sb soff flush dw ha hinv lf hlf
  subst ha
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rlf, _, _, i10, _⟩ := dm_slack_full hinv (dm_pre_slack hpre hinv)
  rw [rlf] at hlf; injection hlf with e; subst e; exact i10

theorem dm_symRestPre_proved {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} :
    ∀ m os args, DeflatePre prog gEnv m0 os0 m os args → DeflateSymRestAt prog gEnv m args m := by
  intro m os args hpre sb soff flush dw sn ha hinv g1 g2
  subst ha
  obtain ⟨sn0, _, ss0, _, _, bs0, _, _, _, _, _, rsn, rss, rbs, _, _, i5, _⟩ := dm_slack_full hinv (dm_pre_slack hpre hinv)
  rw [rsn] at g1; injection g1 with e; subst e
  exact ⟨bs0, ss0, rbs, rss, i5 g2⟩

theorem dm_m11_proved {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} :
    ∀ m os args, DeflatePre prog gEnv m0 os0 m os args →
    ∀ sb soff (flush : BitVec IntKind.i32.bits) dw, args = [.ptr sb soff, .int .i32 flush] →
    DeflateStateInv prog.tags gEnv m (.ptr sb soff) dw →
    ∀ lvl mt, readIntField? prog.tags m (.ptr dw.stBid 0) "internal_state" "level" = some lvl →
      readNatField? prog.tags m (.ptr dw.stBid 0) "internal_state" "matches" = some mt →
      (lvl ≠ 0 ∨ mt = 0) → dmM11HeadClause prog.tags m dw :=
  fun _ _ _ _ _ _ _ _ _ hinv _ _ hl hm hc => dm_m11_of_inv hinv hl hm hc

theorem dm_symRestBlk_proved {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} :
    DMBlockSymRest prog gEnv m0 os0 := by
  intro mm os sb soff flush dw r m1 os1 hinv hbp sn g1 g2
  obtain ⟨⟨_, _, sP, fl, sp, sb', soff', dw', nI, nI', nO, nO', aI, aI', aO, aO', lk, mv, pd, r', hargs, hsP,
    hsp, hret, _, hinvA, hinvB, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hslk⟩,
    _⟩ := hbp
  subst hsp hsP
  injection hargs with e1 e2
  have hs1 := dm_inv_strm hinv
  have hs2 := dm_inv_strm hinvA
  rw [← e1, hs1] at hs2
  simp only [Option.some.injEq, Val.ptr.injEq] at hs2
  obtain ⟨rfl, rfl⟩ := hs2
  have e4 := deflateStateInv_unique_de hinv hinvA
  subst e4
  obtain ⟨sn0, _, ss0, _, _, bs0, _, _, _, _, _, rsn, rss, rbs, _, _, i5, _⟩ := dm_slack_full hinvB hslk
  rw [rsn] at g1; injection g1 with e; subst e
  exact ⟨bs0, ss0, rbs, rss, i5 g2⟩

end Zlib.Proof.DeflateMain

import Zlib.Proof.Deflate.Blocks.LazyEnv
import Zlib.Proof.Deflate.Blocks.FrozenTop
import Zlib.Proof.Deflate.Blocks.Slow.LmFacts

/-! # `deflate_slow` against the frozen merged pre/post (`Zlib.Proof.DeflateBlocksFrozenTopSlow`) -/

namespace Zlib.Proof

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate

/-- At slow entry the merged I2' (`… - match_available …`) bound, as the frozen pre's `dbN1_RestSlackO`
gives it (`dbM1_slowEntryI2_holds`). -/
def dbA2_SlowEntryI2 (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) : Prop :=
  ∀ m os args, dbN1_LevelPosPreOld prog gEnv m0 os0 m os args → ∀ stBid flush, args = [.ptr stBid 0, .int .i32 flush] →
    ∀ ss bs sn se, readNatField? prog.tags m (.ptr stBid 0) "internal_state" "strstart" = some ss →
      readIntField? prog.tags m (.ptr stBid 0) "internal_state" "block_start" = some bs →
      readNatField? prog.tags m (.ptr stBid 0) "internal_state" "sym_next" = some sn →
      readNatField? prog.tags m (.ptr stBid 0) "internal_state" "sym_end" = some se →
      ∀ ma, readIntField? prog.tags m (.ptr stBid 0) "internal_state" "match_available" = some ma →
      (ss : Int) - bs - ma + 86 * ((se : Int) - sn) ≤ 1073741824

theorem dbD1_slowPre2_of_frozen {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m : Mem} {os : OSState} {args : List Val} (hEI : dbA2_SlowEntryI2 prog gEnv m0 os0)
    (hp : dbTF_SlowPreOld prog gEnv m0 os0 m os args) : DeflateSlowPre2 prog gEnv m0 os0 m os args := by
  have hp0 : dbN1_LevelPosPreOld prog gEnv m0 os0 m os args := ⟨hp.1, hp.2.1⟩
  rcases hp with ⟨⟨hlib, sPtr, flush, strmPtr, sb, soff, dw, nI, nO, aI, aO, a1, a2, a3, a4, a5, a6, a7, a8, a9,
      a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24, a25, hslk, hlf⟩,
      ⟨sP2, fl2, lvl, hargs2, hlvl, hlvl0⟩, hM⟩
  subst a2 a3
  have hinv := a7
  rcases hinv.1.2.2.2.2.2.2.2.2.2.2.2.2.1 with ⟨wbits, wsize, wmask, winSize, w1, w2, w3, w4, w5, w6, w7, w8,
    w9, w10, w11, w12, w13, w14, w15, _hh,
    bsS, mlS, pmS, maS, ssS, msS, lkS, plS, mcS, mlzS, gmS, nmS, insS, slS, hwS, wblk,
    q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15,
    e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, wb, wbytes⟩
  rcases hinv.1.2.2.2.2.2.2.2.2.2.2.2.1 with ⟨_, _, lfS, level, _, _, _, _, r3, r5, _⟩
  obtain ⟨stS, rst, _⟩ := hinv.1.2.2.2.2.2.2.2.2.1
  rcases hinv.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1 with ⟨_, _, _, _, snP, seP, _, _, _, _, bv, _, _,
    _, _, _, _, _, _, rP7, rP8, _, _, _, _, r13, _⟩
  refine ⟨⟨⟨hlib, _, flush, _, sb, soff, dw, nI, nO, aI, aO, a1, rfl, rfl, a4, a5, a6, a7, a8, a9, a10, a11,
      a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24, a25⟩, sP2, fl2, lvl, hargs2, hlvl, hlvl0⟩,
    dw.stBid, flush, a1, ⟨hlf, fun sn se h1 h2 => ?_, fun ss bs sn se h1 h2 h3 h4 => ?_, fun bvv h6 => ?_,
    fun sn ss bs ma pl st lf h1 h2 h3 h4 h5 h7 h8 => ?_⟩, hM _ _ a1⟩
  · exact (hslk sn se ssS bsS level bv maS plS mlS stS lfS h1 h2 q5 q1 r5 r13 q4 q8 q2 rst r3).1
  · exact ⟨maS, q4, by rcases e7 with h | h <;> omega, by rcases e7 with h | h <;> omega,
      hEI _ _ _ hp0 dw.stBid flush a1 ss bs sn se h1 h2 h3 h4 maS q4⟩
  · have e : bvv = bv := Option.some.inj (h6.symm.trans r13)
    subst e
    exact (hslk snP seP ssS bsS level bvv maS plS mlS stS lfS rP7 rP8 q5 q1 r5 r13 q4 q8 q2 rst r3).2.2.2.1
  · obtain ⟨_, _, _, _, i5, i6, i7, i8, i9, i10⟩ :=
      hslk sn seP ss bs level bv ma pl mlS st lf h1 rP8 h2 h3 r5 r13 h4 h5 q2 h7 h8
    have f1 : ssS = ss := Option.some.inj (q5.symm.trans h2)
    have f2 : bsS = bs := Option.some.inj (q1.symm.trans h3)
    have f4 : maS = ma := Option.some.inj (q4.symm.trans h4)
    subst f1 f2 f4
    refine ⟨e7, by omega, i5, i6, i7, i8, fun a b ml hml => ?_, i10⟩
    have := Option.some.inj (q2.symm.trans hml); subst this; exact i9 a b

theorem dbD1_frozen_of_spre2 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m : Mem} {os : OSState} {args : List Val}
    (hp : DeflateSlowPre2 prog gEnv m0 os0 m os args) : dbTF_SlowPreOld prog gEnv m0 os0 m os args := by
  rcases hp with ⟨⟨⟨hlib, sPtr, flush, strmPtr, sb, soff, dw, nI, nO, aI, aO, a1, a2, a3, a4, a5, a6, a7, a8, a9,
      a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24, a25⟩,
      sP2, fl2, lvl, hargs2, hlvl, hlvl0⟩, stB3, fl3, hargs3, hx, hM22⟩
  subst a2 a3
  have hargs3' := hargs3
  rw [a1] at hargs3'
  have e3 := (List.cons.inj hargs3').1
  injection e3 with e3a
  subst e3a
  have hargs2' := hargs2
  rw [a1] at hargs2'
  have hsp := (List.cons.inj hargs2').1
  have hlvl' : readIntField? prog.tags m (.ptr dw.stBid 0) "internal_state" "level" = some lvl := by
    rw [hsp]; exact hlvl
  exact ⟨⟨hlib, _, flush, _, sb, soff, dw, nI, nO, aI, aO, a1, rfl, rfl, a4, a5, a6, a7, a8, a9, a10, a11,
      a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24, a25,
      dbD1_slack_of_extra hx rfl hlvl' hlvl0, hx.1⟩, ⟨sP2, fl2, lvl, hargs2, hlvl, hlvl0⟩, fun st fl ha => by
      have e := (List.cons.inj (ha.symm.trans a1)).1
      injection e with e1 _
      subst e1
      exact hM22⟩

theorem dbM1_slowEntryI2_holds {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} :
    dbA2_SlowEntryI2 prog gEnv m0 os0 := by
  intro m os args hp stBid flush hargs ss bs sn se h1 h2 h3 h4 ma h5
  rcases hp with ⟨⟨hlib, sPtr, flush', strmPtr, sb, soff, dw, nI, nO, aI, aO, a1, a2, a3, a4, a5, a6, a7, a8, a9,
      a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24, a25, hslk, hlf⟩, _⟩
  subst a2 a3
  have e := (List.cons.inj (hargs.symm.trans a1)).1
  injection e with e1 _
  subst e1
  have hinv := a7
  rcases hinv.1.2.2.2.2.2.2.2.2.2.2.2.2.1 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, mlS, _, _, _, _, _, plS, _, _, _, _, _, _, _, _,
    _, q2, _, _, _, _, _, q8, _⟩
  rcases hinv.1.2.2.2.2.2.2.2.2.2.2.2.1 with ⟨_, _, lfS, level, _, _, _, _, r3, r5, _⟩
  obtain ⟨stS, rst, _⟩ := hinv.1.2.2.2.2.2.2.2.2.1
  rcases hinv.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1 with ⟨_, _, _, _, _, _, _, _, _, _, bv, _, _,
    _, _, _, _, _, _, _, _, _, _, _, _, r13, _⟩
  exact (hslk sn se ss bs level bv ma plS mlS stS lfS h3 h4 h1 h2 r5 r13 h5 q8 q2 rst r3).2.1

noncomputable def dbD1_toFrozenPreSlow {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {userExt : ExtHandler}
    {fn : FnDef} (h : InitLibzAllProps prog gEnv m0 os0) (hEI : dbA2_SlowEntryI2 prog gEnv m0 os0)
    (f : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) fn
      (DeflateSlowPre2 prog gEnv m0 os0) (dbA1_FrozenBlockPostO prog gEnv m0 os0)) :
    FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) fn
      (dbTF_SlowPreOld prog gEnv m0 os0) (dbA1_FrozenBlockPostO prog gEnv m0 os0) :=
  dbA1_FrozenCallSpec_convert f (fun _ _ _ hp => dbD1_slowPre2_of_frozen hEI hp)
    (fun _ _ _ _ _ _ _ hpo => hpo)
    (fun hslot hp => dbD1_frozen_of_spre2 (deflateSlowPre2_mono h hslot (dbD1_slowPre2_of_frozen hEI hp)))
    (fun hslot hp hpo => slowBlockPost_stack hslot (dbD1_slowPre2_of_frozen hEI hp) hpo)
    (fun hslot hp hpo => slowBlockPost_drop hslot (dbD1_slowPre2_of_frozen hEI hp) hpo)

/-- `deflate_slow` against the frozen merged types (remaining hypotheses as in `dbC3_deflateSlowSpec`). -/
noncomputable def dbD1_deflateSlowSpec {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
   
    (insInv : SymState → Nat → SymState → Prop) (insMeas : SymState → Nat)
    (hH : SlowEntryHeadObl prog gEnv m0 os0) (hfw : FillWindowM11 prog gEnv m0 os0)
    (hP : dbQ5_SlowLmPreObl prog gEnv m0 os0) (hQ : dbQ5_SlowLmPostObl prog gEnv m0 os0)
    (hPrev : dbP6_SlowPrevArmVCS prog gEnv m0 os0 userExt (fillWindowSpec2_closed h userExt)
      (dbL_tfb h userExt) (dbL_fp h userExt) (longestMatchSpec2 h userExt)
      insInv insMeas)
    (hMa : dbP6_SlowMaArmVCS prog gEnv m0 os0 userExt (fillWindowSpec2_closed h userExt)
      (dbL_tfb h userExt) (dbL_fp h userExt) (longestMatchSpec2 h userExt)
      insInv insMeas)
    (hShort : dbP6_SlowElseShortVCS prog gEnv m0 os0 userExt (fillWindowSpec2_closed h userExt)
      (dbL_tfb h userExt) (dbL_fp h userExt) (longestMatchSpec2 h userExt))
    (hM : SlowElseMemObl prog gEnv m0 os0)
    (hB : SlowBreakBflush prog gEnv m0 os0) (hA2 : dbA2_SlowBreakPl prog gEnv m0 os0)
    (hEI : dbA2_SlowEntryI2 prog gEnv m0 os0) (hD : dbP6_ArmsDist prog gEnv m0 os0) :
    FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) deflateTU_fn_deflate_slow
      (dbTF_SlowPreOld prog gEnv m0 os0) (dbA1_FrozenBlockPostO prog gEnv m0 os0) :=
  dbD1_toFrozenPreSlow h hEI
    (dbC3_deflateSlowSpec h userExt insInv insMeas hH hfw hP hQ hPrev hMa hShort hM hB hA2 hD)

end Zlib.Proof

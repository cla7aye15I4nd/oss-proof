import Zlib.Proof.DeflateBlocksFrozenTop
import Zlib.Proof.DeflateBlocksSlowLmFacts

/-! # `deflate_slow` against the frozen merged pre/post (`Zlib.Proof.DeflateBlocksFrozenTopSlow`) -/

namespace Zlib.Proof

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate

theorem dbD1_slowPre2_of_frozen {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m : Mem} {os : OSState} {args : List Val}
    (hp : DeflateLevelPosPre prog gEnv m0 os0 m os args) : DeflateSlowPre2 prog gEnv m0 os0 m os args := by
  rcases hp with ⟨⟨hlib, sPtr, flush, strmPtr, sb, soff, dw, nI, nO, aI, aO, a1, a2, a3, a4, a5, a6, a7, a8, a9,
      a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24, a25, hslk, hlf⟩,
      sP2, fl2, lvl, hargs2, hlvl, hlvl0⟩
  subst a2 a3
  have hinv := a7
  rcases hinv.1.2.2.2.2.2.2.2.2.2.2.2.2.1 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    bsS, _, _, _, ssS, _, _, _, _, _, _, _, _, _, _, _, q1, _, _, _, q5, _⟩
  rcases hinv.1.2.2.2.2.2.2.2.2.2.2.2.1 with ⟨_, _, _, level, _, _, _, _, _, r5, _⟩
  rcases hinv.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1 with ⟨_, _, _, _, snP, seP, _, _, _, _, bv, _, _,
    _, _, _, _, _, _, rP7, rP8, _, _, _, _, r13, _⟩
  refine ⟨⟨⟨hlib, _, flush, _, sb, soff, dw, nI, nO, aI, aO, a1, rfl, rfl, a4, a5, a6, a7, a8, a9, a10, a11,
      a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24, a25⟩, sP2, fl2, lvl, hargs2, hlvl, hlvl0⟩,
    dw.stBid, flush, a1, hlf, fun sn se h1 h2 => (hslk sn se ssS bsS level bv h1 h2 q5 q1 r5 r13).1,
    fun ss bs sn se h1 h2 h3 h4 => ?_, fun bvv h6 => ?_⟩
  · have e1 : ssS = ss := Option.some.inj (q5.symm.trans h1)
    have e2 : bsS = bs := Option.some.inj (q1.symm.trans h2)
    subst e1 e2
    exact (hslk sn se ssS bsS level bv h3 h4 q5 q1 r5 r13).2.1
  · have e : bvv = bv := Option.some.inj (h6.symm.trans r13)
    subst e
    exact (hslk snP seP ssS bsS level bvv rP7 rP8 q5 q1 r5 r13).2.2.2

theorem dbD1_frozen_of_spre2 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m : Mem} {os : OSState} {args : List Val}
    (hp : DeflateSlowPre2 prog gEnv m0 os0 m os args) : DeflateLevelPosPre prog gEnv m0 os0 m os args := by
  rcases hp with ⟨⟨⟨hlib, sPtr, flush, strmPtr, sb, soff, dw, nI, nO, aI, aO, a1, a2, a3, a4, a5, a6, a7, a8, a9,
      a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24, a25⟩,
      sP2, fl2, lvl, hargs2, hlvl, hlvl0⟩, stB3, fl3, hargs3, hx⟩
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
      dbD1_slack_of_extra hx rfl hlvl' hlvl0, hx.1⟩, sP2, fl2, lvl, hargs2, hlvl, hlvl0⟩

noncomputable def dbD1_toFrozenPreSlow {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {userExt : ExtHandler}
    {fn : FnDef} (h : InitLibzAllProps prog gEnv m0 os0)
    (f : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) fn
      (DeflateSlowPre2 prog gEnv m0 os0) (FrozenDeflateBlockPost prog gEnv m0 os0)) :
    FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) fn
      (DeflateLevelPosPre prog gEnv m0 os0) (FrozenDeflateBlockPost prog gEnv m0 os0) :=
  dbA1_FrozenCallSpec_convert f (fun _ _ _ hp => dbD1_slowPre2_of_frozen hp)
    (fun _ _ _ _ _ _ _ hpo => hpo)
    (fun hslot hp => dbD1_frozen_of_spre2 (deflateSlowPre2_mono h hslot (dbD1_slowPre2_of_frozen hp)))
    (fun hslot hp hpo => slowBlockPost_stack hslot (dbD1_slowPre2_of_frozen hp) hpo)
    (fun hslot hp hpo => slowBlockPost_drop hslot (dbD1_slowPre2_of_frozen hp) hpo)

/-- `deflate_slow` against the frozen merged types (remaining hypotheses as in `dbC3_deflateSlowSpec`). -/
noncomputable def dbD1_deflateSlowSpec {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (hHdrSmall : Zlib.Proof.TreesFlushBlock.HdrSmallObl)
    (insInv : SymState → Nat → SymState → Prop) (insMeas : SymState → Nat)
    (hH : SlowEntryHeadObl prog gEnv m0 os0) (hfw : FillWindowM11 prog gEnv m0 os0)
    (hP : dbQ5_SlowLmPreObl prog gEnv m0 os0) (hQ : dbQ5_SlowLmPostObl prog gEnv m0 os0)
    (hPrev : dbP6_SlowPrevArmVCS prog gEnv m0 os0 userExt (fillWindowSpec2_closed h userExt)
      (trFlushBlockSpecF_closed h userExt hHdrSmall) (flushPendingSpec h userExt) (longestMatchSpec2 h userExt)
      insInv insMeas)
    (hMa : dbP6_SlowMaArmVCS prog gEnv m0 os0 userExt (fillWindowSpec2_closed h userExt)
      (trFlushBlockSpecF_closed h userExt hHdrSmall) (flushPendingSpec h userExt) (longestMatchSpec2 h userExt)
      insInv insMeas)
    (hShort : dbP6_SlowElseShortVCS prog gEnv m0 os0 userExt (fillWindowSpec2_closed h userExt)
      (trFlushBlockSpecF_closed h userExt hHdrSmall) (flushPendingSpec h userExt) (longestMatchSpec2 h userExt))
    (hM : SlowElseMemObl prog gEnv m0 os0)
    (hB : SlowBreakBflush prog gEnv m0 os0) :
    FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) deflateTU_fn_deflate_slow
      (DeflateLevelPosPre prog gEnv m0 os0) (FrozenDeflateBlockPost prog gEnv m0 os0) :=
  dbD1_toFrozenPreSlow h
    (dbC3_deflateSlowSpec h userExt hHdrSmall insInv insMeas hH hfw hP hQ hPrev hMa hShort hM hB)

end Zlib.Proof

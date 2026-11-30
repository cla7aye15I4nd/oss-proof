import Zlib.Proof.Gzwrite.Zero.Help
import Zlib.Proof.Gzwrite.Init.DeflOkEff

/-! # Uniqueness of the `GZ_WRITE` witness (`Zlib.Proof.GzwriteWitUnique`)

Two witnesses of the write invariant on the same handle in the same memory coincide: `path`, `msg`, `in`, `out`
and the deflate witness are all determined by fields of `gz_state` / `strm`.  This is what turns an existential
(incoherent) callee post into a coherent one once the callee post states the invariant of its pre-witness. -/

namespace Zlib.Proof
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzwrite Zlib.Proof.GzlibCore

theorem gzw_gw_unique {tP cX cI tP' cX' cI' : Bool} {tags : TypeEnv} {gEnv : Env} {m : Mem} {gw1 gw2 : GzWitness}
    (h1 : GzStateInvBase tP cX cI tags gEnv m gw1) (h2 : GzStateInvBase tP' cX' cI' tags gEnv m gw2)
    (hg : gw1.gzBid = gw2.gzBid)
    (hmode : readIntField? tags m (.ptr gw1.gzBid 0) "gz_state" "mode" = some 31153) : gw1 = gw2 := by
  obtain ⟨g1, p1, ms1, i1, o1, s1⟩ := gw1
  obtain ⟨g2, p2, ms2, i2, o2, s2⟩ := gw2
  try dsimp only at hg hmode
  subst hg
  rcases h1 with ⟨_, _, ⟨_, _, _, hp1⟩, hm1, mode, fd, size, want, direct, again, past, level, strat, skip, err, xHave,
    xPos, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, _, _, hz1, _,
    hw1⟩
  rcases h2 with ⟨_, _, ⟨_, _, _, hp2⟩, hm2, mode', fd', size', want', direct', again', past', level', strat', skip',
    err', xHave', xPos', f1', f2', f3', f4', f5', f6', f7', f8', f9', f10', f11', f12', f13', _, _, _, _, _, _, _, _,
    _, _, _, _, hz2, _, hw2⟩
  simp only at hp1 hp2 hm1 hm2 hz1 hz2 hw1 hw2 f1 f3 f5 f1' f3' f5'
  rw [hmode] at f1 f1'; cases f1; cases f1'
  have ep : p1 = p2 := by
    have := hp1.symm.trans hp2; simp only [Option.some.injEq, Val.ptr.injEq, and_true] at this; exact this
  subst ep
  have ems : ms1 = ms2 := by
    cases ms1 with
    | none =>
      cases ms2 with
      | none => rfl
      | some b => obtain ⟨_, _, _, h⟩ := hm2; rw [hm1] at h; cases h
    | some a =>
      cases ms2 with
      | none => obtain ⟨_, _, _, h⟩ := hm1; rw [hm2] at h; cases h
      | some b =>
        obtain ⟨_, _, _, ha⟩ := hm1; obtain ⟨_, _, _, hb⟩ := hm2
        have := ha.symm.trans hb; simp only [Option.some.injEq, Val.ptr.injEq, and_true] at this; rw [this]
  subst ems
  rw [f3] at f3'; cases f3'
  rw [f5] at f5'; cases f5'
  by_cases hs0 : size = 0
  · obtain ⟨ei1, eo1, es1, _⟩ := hz1 hs0
    obtain ⟨ei2, eo2, es2, _⟩ := hz2 hs0
    rw [ei1, eo1, es1, ei2, eo2, es2]
  · obtain ⟨hd1, _, ib1, _, hi1, _, _, _, _, _, hif1, _, hd11, hd01⟩ := hw1 ⟨by omega, rfl⟩
    obtain ⟨_, _, ib2, _, hi2, _, _, _, _, _, hif2, _, hd12, hd02⟩ := hw2 ⟨by omega, rfl⟩
    have ei : ib1 = ib2 := by
      have := hif1.symm.trans hif2; simp only [Option.some.injEq, Val.ptr.injEq, and_true] at this; exact this
    subst ei
    try dsimp only at hi1 hi2
    rw [hi1, hi2]
    rcases hd1 with hd | hd
    · obtain ⟨ob1, dw1, _, _, _, _, ho1, hs1, _, _, _, _, _, hof1, hD1, _⟩ := hd01 hd
      obtain ⟨ob2, dw2, _, _, _, _, ho2, hs2, _, _, _, _, _, hof2, hD2, _⟩ := hd02 hd
      try dsimp only at ho1 ho2 hs1 hs2
      have eo : ob1 = ob2 := by
        have := hof1.symm.trans hof2; simp only [Option.some.injEq, Val.ptr.injEq, and_true] at this; exact this
      subst eo
      have est := hD1.1.2.2.1.symm.trans hD2.1.2.2.1
      simp only [Option.some.injEq, Val.ptr.injEq, and_true] at est
      rw [ho1, ho2, hs1, hs2, gzw_dw_unique hD1.1 hD2.1 est]
    · obtain ⟨eo1, es1⟩ := hd11 hd
      obtain ⟨eo2, es2⟩ := hd12 hd
      rw [eo1, es1, eo2, es2]

/-- The coherence clause of `GzCompPostC` from a frozen step for the call's own pre-witness. -/
theorem gzw_compCoh_of_own {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m : Mem} {os : OSState} {gwP gw' : GzWitness} {m' : Mem} {os' : OSState} {args : List Val} {fl : BitVec 32}
    (hargs : args = [.ptr gwP.gzBid 0, .int .i32 fl])
    (hP : GzWriteStepPreCore false prog gEnv m0 os0 m os gwP)
    (hg : gw'.gzBid = gwP.gzBid) (hin : gw'.in? = gwP.in?) (hib : ∀ ib, gwP.in? = some ib → m'.blocks ib = m.blocks ib)
    (F : FrozenGzWriteStepPostCore false prog gEnv m0 os0 m os gwP m' os' gw') :
    ∀ (gw : GzWitness) (flush : BitVec 32), args = [.ptr gw.gzBid 0, .int .i32 flush] →
      GzWriteStepPreCore false prog gEnv m0 os0 m os gw →
      ∀ sz, readNatField? prog.tags m (.ptr gw.gzBid 0) "gz_state" "size" = some sz → 0 < sz →
      ∃ gw'', gw''.gzBid = gw.gzBid ∧ gw''.in? = gw.in? ∧ (∀ ib, gw.in? = some ib → m'.blocks ib = m.blocks ib) ∧
        FrozenGzWriteStepPostCore false prog gEnv m0 os0 m os gw m' os' gw'' := by
  intro gw flush ha hX _ _ _
  have hb : gw.gzBid = gwP.gzBid := by
    rw [hargs] at ha; simp only [List.cons.injEq, Val.ptr.injEq, and_true] at ha; exact ha.1.symm
  have e : gwP = gw := gzw_gw_unique hP.2.1 hX.2.1 hb.symm hP.2.2.1
  subst e
  exact ⟨gw', hg, hin, hib, F⟩

end Zlib.Proof

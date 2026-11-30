import Zlib.Proof.Gzwrite.Init.Preds

/-! # The coherent `gz_init` post (`Zlib.Proof.GzwriteInitCoh`)

`FrozenGzInitPostC` adds to the frozen post that every pre-state witness has a frozen step to the post-state.
Witness uniqueness (copies of `gzw_dw_unique` / `gzw_gw_unique`, placed here to be available early in the
`gz_init` chain) turns the step for the call's own witness into that clause. -/

namespace Zlib.Proof
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzwrite Zlib.Proof.GzlibCore

theorem gzw_dw_unique0 {tags : TypeEnv} {gEnv : Env} {m : Mem} {sp1 sp2 : Val} {dw1 dw2 : DeflateWitness}
    (h1 : DeflateStateInvCore tags gEnv m sp1 dw1) (h2 : DeflateStateInvCore tags gEnv m sp2 dw2)
    (hst : dw1.stBid = dw2.stBid) : dw1 = dw2 := by
  obtain ⟨s1, w1, p1, hd1, b1⟩ := dw1
  obtain ⟨s2, w2, p2, hd2, b2⟩ := dw2
  simp only at hst
  subst hst
  rcases h1.2.2.2.2.2.2.2.2.2.2.2.2.1 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, wa, _, pa, _, _, _, ⟨_, _, _, _, _, _,
    _, _, _, _, _, _, _, _, _, _, _, _, ha, _⟩, _⟩
  rcases h2.2.2.2.2.2.2.2.2.2.2.2.2.1 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, wb, _, pb, _, _, _, ⟨_, _, _, _, _, _,
    _, _, _, _, _, _, _, _, _, _, _, _, hb, _⟩, _⟩
  rcases h1.2.2.2.2.2.2.2.2.2.2.2.2.2.1 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, qa, _⟩
  rcases h2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, qb, _⟩
  have e1 := wa.symm.trans wb
  have e2 := pa.symm.trans pb
  have e3 := ha.symm.trans hb
  have e4 := qa.symm.trans qb
  simp only [Option.some.injEq, Val.ptr.injEq, and_true] at e1 e2 e3 e4
  subst e1 e2 e3 e4
  rfl

theorem gzw_gw_unique0 {tP cX cI tP' cX' cI' : Bool} {tags : TypeEnv} {gEnv : Env} {m : Mem} {gw1 gw2 : GzWitness}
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
      rw [ho1, ho2, hs1, hs2, gzw_dw_unique0 hD1.1 hD2.1 est]
    · obtain ⟨eo1, es1⟩ := hd11 hd
      obtain ⟨eo2, es2⟩ := hd12 hd
      rw [eo1, es1, eo2, es2]

/-- The coherent `gz_init` post without the rest-point clause (the form `gz_zero`'s environment uses). -/
def FrozenGzInitPostC0 (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (m : Mem) (os : OSState) (args : List Val) (ret : Val) (m' : Mem) (os' : OSState) : Prop :=
  FrozenGzInitPost prog gEnv m0 os0 m os args ret m' os' ∧
  ∀ gwX : GzWitness, args = [.ptr gwX.gzBid 0] → GzWriteStepPre prog gEnv m0 os0 m os gwX →
    ∃ gw', FrozenGzWriteStepPost prog gEnv m0 os0 m os gwX m' os' gw'

/-- The coherent `gz_init` post: `FrozenGzInitPostC0` plus "`gz_init` ends at a rest point" (`GzWriteRest`; on
success `next_in = NULL`, `avail_in = 0`; on failure `size = 0`). -/
def FrozenGzInitPostC (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (m : Mem) (os : OSState) (args : List Val) (ret : Val) (m' : Mem) (os' : OSState) : Prop :=
  FrozenGzInitPost prog gEnv m0 os0 m os args ret m' os' ∧
  (∀ gwX : GzWitness, args = [.ptr gwX.gzBid 0] → GzWriteStepPre prog gEnv m0 os0 m os gwX →
    ∃ gw', FrozenGzWriteStepPost prog gEnv m0 os0 m os gwX m' os' gw') ∧
  ∀ gz, args = [.ptr gz 0] → GzWriteRest prog.tags m' gz

theorem gzw_rest_of_size0 {tags : TypeEnv} {m : Mem} {gz : BlockId}
    (hs : readNatField? tags m (.ptr gz 0) "gz_state" "size" = some 0) : GzWriteRest tags m gz := by
  intro size hsz hpos
  rw [hs] at hsz; cases hsz; omega

theorem gzw_rest_of_null {tags : TypeEnv} {m : Mem} {gz : BlockId}
    (hni : readField? tags m (.ptr gz 136) "z_stream_s" "next_in" = some .null)
    (hav : readNatField? tags m (.ptr gz 136) "z_stream_s" "avail_in" = some 0) : GzWriteRest tags m gz := by
  intro _ _ _ _ _ _ nI aI hn ha
  rw [hni] at hn; rw [hav] at ha; cases hn; cases ha
  exact Or.inl ⟨rfl, Or.inl rfl⟩

theorem gzw_initPostC_mk {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m : Mem} {os : OSState} {gw : GzWitness} {rv : Val} {m' : Mem} {os' : OSState} {gw1 : GzWitness}
    (hP : GzWriteStepPre prog gEnv m0 os0 m os gw)
    (P : GzInitPost prog gEnv m0 os0 m os [.ptr gw.gzBid 0] rv m' os')
    (F : FrozenGzWriteStepPost prog gEnv m0 os0 m os gw m' os' gw1)
    (hR : GzWriteRest prog.tags m' gw.gzBid) :
    FrozenGzInitPostC prog gEnv m0 os0 m os [.ptr gw.gzBid 0] rv m' os' := by
  refine ⟨⟨P, gw, gw1, rfl, F⟩, fun gwX ha hX => ⟨gw1, ?_⟩, fun gz ha => ?_⟩
  rotate_left
  · have hg : gz = gw.gzBid := by
      simp only [List.cons.injEq, Val.ptr.injEq, and_true] at ha; exact ha.symm
    rw [hg]; exact hR
  have hg : gwX.gzBid = gw.gzBid := by
    simp only [List.cons.injEq, Val.ptr.injEq, and_true] at ha; exact ha.symm
  have e : gwX = gw := gzw_gw_unique0 hX.2.1 hP.2.1 hg hX.2.2.1
  subst e; exact F

end Zlib.Proof

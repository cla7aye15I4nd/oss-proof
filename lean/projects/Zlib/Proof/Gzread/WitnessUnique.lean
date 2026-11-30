import Zlib.Proof.Gzread.InflWitness

/-! # A `GZ_READ` witness is determined by the memory (`Zlib.Proof.GzreadWitnessUnique`) -/

namespace Zlib.Proof
open C99 Machine C99.Sem C99.Proof

theorem gzL_ptr0_inj {a b : BlockId} (h : (some (Val.ptr a 0) : Option Val) = some (.ptr b 0)) : a = b := by
  injection h with h; injection h

theorem GzStateInvBase.gzr_witness_unique {tP cX cI tP' cX' cI' : Bool} {tags : TypeEnv} {gEnv : Env} {m : Mem}
    {gw1 gw2 : GzWitness} (h1 : GzStateInvBase tP cX cI tags gEnv m gw1)
    (h2 : GzStateInvBase tP' cX' cI' tags gEnv m gw2) (hgz : gw1.gzBid = gw2.gzBid)
    (hmode : readIntField? tags m (.ptr gw1.gzBid 0) "gz_state" "mode" = some 7247) : gw1 = gw2 := by
  rcases gw1 with ⟨gz, p1, ms1, in1, out1, st1⟩
  rcases gw2 with ⟨gz2, p2, ms2, in2, out2, st2⟩
  dsimp only at hgz hmode
  subst hgz
  rcases h1 with ⟨_, _, ⟨_, _, _, hp1⟩, hm1, mode, _, size, _, _, _, _, _, _, _, _, _, _,
    f1, _, f3, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hz1, hr1, _⟩
  rcases h2 with ⟨_, _, ⟨_, _, _, hp2⟩, hm2, mode2, _, size2, _, _, _, _, _, _, _, _, _, _,
    g1, _, g3, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hz2, hr2, _⟩
  dsimp only at hp1 hp2 hm1 hm2 f1 f3 g1 g3 hz1 hz2 hr1 hr2
  rw [hp1] at hp2
  have hp := gzL_ptr0_inj hp2
  subst hp
  rw [f3] at g3; cases g3
  rw [hmode] at f1; cases f1
  rw [hmode] at g1; cases g1
  have hms : ms1 = ms2 := by
    cases ms1 with
    | none =>
      cases ms2 with
      | none => rfl
      | some y => obtain ⟨_, _, _, e⟩ := hm2; rw [hm1] at e; cases e
    | some x =>
      cases ms2 with
      | none => obtain ⟨_, _, _, e⟩ := hm1; rw [hm2] at e; cases e
      | some y =>
        obtain ⟨_, _, _, e1⟩ := hm1; obtain ⟨_, _, _, e2⟩ := hm2; rw [e1] at e2; rw [gzL_ptr0_inj e2]
  subst hms
  by_cases hs : size = 0
  · obtain ⟨a1, a2, a3, _⟩ := hz1 hs
    obtain ⟨c1, c2, c3, _⟩ := hz2 hs
    subst a1 a2 a3 c1 c2 c3; rfl
  · have hpos : 0 < size := Nat.pos_of_ne_zero hs
    obtain ⟨_, iB, oB, iw, _, _, a1, a2, a3, _, _, _, _, _, ai, _, _, _, _, _, ao, aw, _⟩ := hr1 ⟨hpos, rfl⟩
    obtain ⟨_, iB', oB', iw', _, _, c1, c2, c3, _, _, _, _, _, ci, _, _, _, _, _, co, cw, _⟩ := hr2 ⟨hpos, rfl⟩
    rw [ai] at ci; rw [ao] at co
    have e1 := gzL_ptr0_inj ci
    have e2 := gzL_ptr0_inj co
    have e3 := InflateStateInv.gzr_witness_unique aw cw
    subst a1 a2 a3 c1 c2 c3 e1 e2 e3; rfl

end Zlib.Proof

import Zlib.Proof.Gzread.Look.Top.Top16
import Zlib.Proof.Gzread.StepTrans
import Zlib.Proof.Gzread.Look.Post1

/-! # `gz_look`: composing a successful `gz_avail` with a pre-tied `gz_look` tail post, and the
post-avail `inflateReset` tail (`Zlib.Proof.GzreadLookAvailThen`) -/

namespace Zlib.Proof.Gzread
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof Zlib.Proof.GzlibCore
set_option maxRecDepth 200000

theorem gzr_stepPre_of_post {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m : Mem} {os : OSState} {gw : GzWitness} {X : BlockSet} {m' : Mem} {os' : OSState} {gw' : GzWitness}
    (S : GzReadStepPost prog gEnv m0 os0 m os gw X m' os' gw') : GzReadStepPre prog gEnv m0 os0 m' os' gw' :=
  ⟨S.1, S.2.2.2.2.1, S.2.2.2.2.2.1, S.2.2.2.2.2.2.1, S.2.2.2.2.2.2.2.2.1, S.2.2.2.2.2.2.2.2.2.2.2.2.2⟩

theorem gzr_availIn_of_inv {tP cX cI : Bool} {tags : TypeEnv} {gEnv : Env} {m : Mem} {gw : GzWitness} {sz : Nat}
    (h : GzStateInvBase tP cX cI tags gEnv m gw)
    (hmd : readIntField? tags m (.ptr gw.gzBid 0) "gz_state" "mode" = some 7247)
    (hszF : readNatField? tags m (.ptr gw.gzBid 0) "gz_state" "size" = some sz) (hpos : 0 < sz) :
    ∃ a, readNatField? tags m (.ptr gw.gzBid 136) "z_stream_s" "avail_in" = some a := by
  rcases h with ⟨_, _, _, _, mode, _, size, _, _, _, _, _, _, _, _, _, _,
    f1, _, f3, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hread, _⟩
  rw [hszF] at f3; cases f3
  rw [hmd] at f1; cases f1
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, ⟨_, a, _, ha, _⟩, _⟩ :=
    hread ⟨hpos, rfl⟩
  exact ⟨a, ha⟩

/-- Budget bookkeeping of the composition (standalone arithmetic). -/
theorem gzr_budget_compose {rb rb1 rb' a0 a1 : Nat} {P : Prop}
    (e2 : rb1 ≤ rb) (g2 : rb' < rb1 ∨ (rb' = rb1 ∧ P))
    (hlt : a0 < a1 → rb1 < rb) (hle : a0 ≤ a1) :
    rb' < rb ∨ (rb' = rb ∧ a1 = a0 ∧ P) := by
  rcases g2 with g | ⟨g, gP⟩
  · left; omega
  · rcases Nat.lt_or_ge a0 a1 with h | h
    · left; have := hlt h; omega
    · rcases Nat.lt_or_ge rb1 rb with h' | h'
      · left; omega
      · right; exact ⟨by omega, by omega, gP⟩

theorem gzr_lookAt_avail_then {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m : Mem} {os : OSState} {gz : BlockId} {m' : Mem} {os' : OSState} {r : BitVec 32} {a1 : Nat}
    {rv : Val} {m4 : Mem} {os4 : OSState} {sz : Nat}
    (hszF : readNatField? prog.tags m (.ptr gz 0) "gz_state" "size" = some sz) (hspos : 0 < sz)
    (hpo : FrozenGzAvailPostE prog gEnv m0 os0 m os [.ptr gz 0] (.int .i32 r) m' os') (hr : r.toInt ≠ -1)
    (ha1 : readNatField? prog.tags m' (.ptr gz 136) "z_stream_s" "avail_in" = some a1)
    (L : GzrLookAt prog gEnv m0 os0 m' os' [.ptr gz 0] rv m4 os4) :
    GzrLookAt prog gEnv m0 os0 m os [.ptr gz 0] rv m4 os4 := by
  obtain ⟨gw, r1, gw', hargs, hrv, hstA, ⟨hr01, _, _, _, _, hf1, hf2, _, _, hr0, hbud1, hbud2, hstep⟩, hfz⟩ := hpo.2.2
  cases hrv
  have hargs' := hargs
  simp only [List.cons.injEq, Val.ptr.injEq, and_true] at hargs'
  subst hargs'
  have hr0' : r.toInt = 0 := by rcases hr01 with h | h; exact h; exact absurd h hr
  have hbid' : gw'.gzBid = gw.gzBid := hstep.2.2.1
  obtain ⟨gw1, rL, gw2, hargsL, hretL, hstL, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12⟩ := L
  simp only [List.cons.injEq, Val.ptr.injEq, and_true] at hargsL
  have e1 : gw' = gw1 := GzStateInvBase.gzr_witness_unique hstep.2.2.2.2.1 hstL.2.1 (hbid'.trans hargsL)
    hstep.2.2.2.2.2.1
  subst e1
  have hpos : readIntField? prog.tags m' (.ptr gw'.gzBid 0) "gzFile_s" "pos" =
      readIntField? prog.tags m (.ptr gw.gzBid 0) "gzFile_s" "pos" := by
    unfold readIntField?; rw [hf2 "pos" (by simp)]
  have hhave : readNatField? prog.tags m' (.ptr gw'.gzBid 0) "gzFile_s" "have" =
      readNatField? prog.tags m (.ptr gw.gzBid 0) "gzFile_s" "have" := by
    unfold readNatField?; rw [hf2 "have" (by simp)]
  have hown : ∀ b ∈ gw.ownedList, (m.blocks b).isSome = true := fun b hb => by
    obtain ⟨blk, hblk, _⟩ := hstA.2.1.owned_heap b hb; rw [hblk]; rfl
  have hsm : readNatField? prog.tags m' (.ptr gw'.gzBid 0) "gz_state" "size" =
      readNatField? prog.tags m (.ptr gw.gzBid 0) "gz_state" "size" := by
    unfold readNatField?; rw [hf1 "size" (by simp)]
  refine ⟨gw, rL, gw2, hargs, hretL, hstA, w1, fun hI => w2 (hI.tighten hstep.2.2.2.2.1 hpos hhave),
    w3.trans hpos, w4.trans (by unfold readIntField?; rw [hf1 "skip" (by simp)]),
    fun h0 hrr => w5 (by rw [hhave]; exact h0) hrr, fun h0 hrr hh => ?_, fun rb hrb => ?_,
    fun hb => w8 (hbud2 hb), frozenGzReadStepPost_trans hown hfz w9, fun hrr => ?_, w11,
    w12.imp (fun e => e.trans hsm) (fun e => hsm.symm.trans e)⟩
  · obtain ⟨x, y⟩ := w6 (by rw [hhave]; exact h0) hrr hh
    refine ⟨x, y.imp id (fun hb rb hrb => ?_)⟩
    obtain ⟨rb1, f1, f2⟩ := hbud1 rb hrb
    obtain ⟨rb', g1, g2⟩ := hb rb1 f1
    exact ⟨rb', g1, by omega⟩
  · obtain ⟨rb1, f1, f2⟩ := hbud1 rb hrb
    obtain ⟨rb', g1, g2⟩ := w7 rb1 f1
    exact ⟨rb', g1, by omega⟩
  · obtain ⟨sz, how', c1, c2, c3, c4, c5, c6⟩ := w10 hrr
    refine ⟨sz, how', c1, c2, c3, c4, fun h2 => ?_, c6⟩
    obtain ⟨iw', d1, d2, d3, d4⟩ := c5 h2
    refine ⟨iw', d1, d2, d3, fun rb hrb => ?_⟩
    obtain ⟨rb1, f1, f2⟩ := hbud1 rb hrb
    obtain ⟨rb', g1, g2⟩ := d4 rb1 f1
    refine ⟨rb', g1, ?_⟩
    obtain ⟨a0, ha0⟩ : ∃ a0, readNatField? prog.tags m (.ptr gw.gzBid 136) "z_stream_s" "avail_in" = some a0 := by
      exact gzr_availIn_of_inv hstA.2.1 hstA.2.2.1 hszF hspos
    have ha1' : readNatField? prog.tags m' (.ptr gw'.gzBid 136) "z_stream_s" "avail_in" = some a1 := by
      rw [hbid']; exact ha1
    obtain ⟨_, _, c3', c4'⟩ := hr0 hr0' a0 a1 ha0 ha1'
    have hlt : a0 < a1 → rb1 < rb := fun h => by
      obtain ⟨rb2, h1, h2⟩ := c3' h rb hrb
      rw [f1] at h1; cases h1; exact h2
    rcases gzr_budget_compose f2 g2 hlt c4' with h | ⟨h, hA, hP⟩
    · exact Or.inl h
    · refine Or.inr ⟨h, fun x0 x' hx0 hx' => ?_⟩
      rw [ha0] at hx0; cases hx0
      have := hP a1 x' ha1' hx'
      omega

end Zlib.Proof.Gzread

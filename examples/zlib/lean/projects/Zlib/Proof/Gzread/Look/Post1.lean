import Zlib.Proof.Gzread.PostsCoh
import Zlib.Proof.Gzread.Look.Spec

/-! # `gz_look` returns right after a `gz_avail` call (`Zlib.Proof.GzreadLookPost1`)

`FrozenGzLookPost` from `FrozenGzAvailPost` when `gz_look` returns the `gz_avail` result (`-1`) or
returns `0` without further stores. -/

namespace Zlib.Proof
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof.GzlibCore
set_option maxRecDepth 200000

/-- The tight position bound transfers when `x.pos` / `x.have` keep their values. -/
theorem GzStateInvBase.tighten {cX0 cI0 cX cI : Bool} {tags : TypeEnv} {gEnv : Env} {m m' : Mem} {gw gw' : GzWitness}
    (h0 : GzStateInvBase true cX0 cI0 tags gEnv m gw) (h1 : GzStateInvBase false cX cI tags gEnv m' gw')
    (hpos : readIntField? tags m' (.ptr gw'.gzBid 0) "gzFile_s" "pos" = readIntField? tags m (.ptr gw.gzBid 0) "gzFile_s" "pos")
    (hhave : readNatField? tags m' (.ptr gw'.gzBid 0) "gzFile_s" "have" =
      readNatField? tags m (.ptr gw.gzBid 0) "gzFile_s" "have") :
    GzStateInvBase true cX cI tags gEnv m' gw' := by
  rcases h0 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, xHave0, xPos0,
    _, _, _, _, _, _, _, _, _, _, _, g12, g13, _, _, _, _, _, _, _, _, c9, _⟩
  rcases h1 with ⟨hnd, hgz, hpath, hmsg, mode, fd, size, want, direct, again, past, level,
    strategy, skip, err, xHave, xPos, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13,
    b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, r1, r2, r3, r4, r5⟩
  have e1 : xPos = xPos0 := by rw [hpos, g13] at f13; cases f13; rfl
  have e2 : xHave = xHave0 := by rw [hhave, g12] at f12; cases f12; rfl
  subst e1 e2
  exact ⟨hnd, hgz, hpath, hmsg, mode, fd, size, want, direct, again, past, level,
    strategy, skip, err, xHave, xPos, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13,
    b1, b2, b3, b4, b5, b6, b7, b8, c9, b10, r1, r2, r3, r4, r5⟩

/-- `gz_look` returning right after `gz_avail` with the `gz_avail` result `r`. -/
theorem frozenGzLookPost_of_avail {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m : Mem} {os : OSState} {gz : BlockId} {m' : Mem} {os' : OSState} {r : BitVec 32} {sz : Nat}
    (hp : GzLookPre prog gEnv m0 os0 m os [.ptr gz 0])
    (hsz : readNatField? prog.tags m (.ptr gz 0) "gz_state" "size" = some sz) (hszpos : 0 < sz)
    (hpo : FrozenGzAvailPostE prog gEnv m0 os0 m os [.ptr gz 0] (.int .i32 r) m' os')
    (HX : r.toInt = 0 → ∃ a0 a', readNatField? prog.tags m (.ptr gz 136) "z_stream_s" "avail_in" = some a0 ∧
      readNatField? prog.tags m' (.ptr gz 136) "z_stream_s" "avail_in" = some a' ∧ (a' = 0 ∨ a0 < a')) :
    GzrLookAt prog gEnv m0 os0 m os [.ptr gz 0] (.int .i32 r) m' os' := by
  obtain ⟨gw, r1, gw', hargs, hrv, hstA, ⟨hr01, _, _, _, _, hf1, hf2, _, _, hr0, hbud1, hbud2, hstep⟩, hfz⟩ := hpo.2.2
  cases hrv
  have hargs' := hargs
  simp only [List.cons.injEq, Val.ptr.injEq, and_true] at hargs'
  subst hargs'
  obtain ⟨gwL, hargsL, hstepL, hhowL, hhaveL⟩ := hp
  simp only [List.cons.injEq, Val.ptr.injEq, and_true] at hargsL
  have hbid' : gw'.gzBid = gw.gzBid := hstep.2.2.1
  have hpos : readIntField? prog.tags m' (.ptr gw'.gzBid 0) "gzFile_s" "pos" =
      readIntField? prog.tags m (.ptr gw.gzBid 0) "gzFile_s" "pos" := by
    unfold readIntField?; rw [hf2 "pos" (by simp)]
  have hhave : readNatField? prog.tags m' (.ptr gw'.gzBid 0) "gzFile_s" "have" =
      readNatField? prog.tags m (.ptr gw.gzBid 0) "gzFile_s" "have" := by
    unfold readNatField?; rw [hf2 "have" (by simp)]
  have hhow' : readIntField? prog.tags m' (.ptr gw'.gzBid 0) "gz_state" "how" = some 0 := by
    rw [← hargsL] at hhowL
    have e := hf1 "how" (by simp); rw [hbid'] at e ⊢
    exact readIntField?_of_field_eq e hhowL
  refine ⟨gw, r, gw', hargs, rfl, hstA, hr01, fun hI => hI.tighten hstep.2.2.2.2.1 hpos hhave,
    hpos, by unfold readIntField?; rw [hf1 "skip" (by simp)],
    fun h0 _ => by rw [hhave]; exact h0, fun h0 hr0' _ => ⟨by rw [hhave]; exact h0, ?_⟩, hbud1, hbud2, hfz,
    fun _ => ⟨sz, 0, by have e := hf1 "size" (by simp); rw [hbid'] at e ⊢; exact readNatField?_of_field_eq e hsz, ?_, hhow', Or.inl rfl,
      fun h2 => absurd h2 (by decide), fun h1 => absurd h1 (by decide)⟩, fun _ hs0 => by
      have e := hf1 "size" (by simp); rw [hbid'] at e hs0
      rw [readNatField?_of_field_eq e hsz] at hs0; cases hs0; omega,
      Or.inl (by have e := hf1 "size" (by simp); rw [hbid'] at e ⊢; exact gzr_natField_eq e)⟩
  · obtain ⟨a0, a', ha0, ha', hc⟩ := HX hr0'
    rw [← hbid'] at ha'
    obtain ⟨c1, _, c3, _⟩ := hr0 hr0' a0 a' ha0 ha'
    rcases hc with h0' | hlt
    · subst h0'; exact Or.inl ⟨c1 rfl, ha'⟩
    · exact Or.inr (c3 hlt)
  · rcases hstepL.2.1 with ⟨_, _, _, _, mode, fd, size, want, _, _, _, _, _, _, _, _, _,
      _, _, f3, f4, _, _, _, _, _, _, _, _, _, _, _, b3, _, b5, _⟩
    rw [← hargsL, hsz] at f3
    have hs : size = sz := by cases f3; rfl
    subst hs
    rcases b5 with h0 | h0
    · exact absurd h0 (Nat.pos_iff_ne_zero.mp hszpos)
    · rw [h0]; exact b3

end Zlib.Proof

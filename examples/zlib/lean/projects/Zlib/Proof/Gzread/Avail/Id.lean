import Zlib.Proof.Gzread.Avail.Spec

/-! # `gz_avail` exits that leave the state untouched (`Zlib.Proof.GzreadAvailId`)

`return -1` after the `state->err` test and `return 0` when `state->eof != 0`. -/

namespace Zlib.Proof
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof.GzlibCore
set_option maxRecDepth 200000

theorem frozenGzAvailPost_id {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m : Mem} {os : OSState} {gz : BlockId} {r : BitVec 32}
    (hp : GzAvailPre prog gEnv m0 os0 m os [.ptr gz 0])
    (hr : (r.toInt = -1 ∧ ∃ e, readIntField? prog.tags m (.ptr gz 0) "gz_state" "err" = some e ∧ e ≠ 0) ∨
      (r.toInt = 0 ∧ ∃ eof, readIntField? prog.tags m (.ptr gz 0) "gz_state" "eof" = some eof ∧ eof ≠ 0)) :
    FrozenGzAvailPostE prog gEnv m0 os0 m os [.ptr gz 0] (.int .i32 r) m os := by
  obtain ⟨gw, sz, hargs, hstep, _⟩ := hp
  have hargs' := hargs
  simp only [List.cons.injEq, Val.ptr.injEq, and_true] at hargs'
  subst hargs'
  have F := frozenGzReadStepPost_of_gzOnly hstep (OSLocalEffect.refl m os) (fun r hr => by cases hr) hstep.2.1
    hstep.2.2.1 hstep.2.2.2.2.2
  have B : GzrAvailPostW prog gEnv m0 os0 m os gw r gw m os := by
    refine ⟨?_, rfl, rfl, rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl,
      fun _ _ => rfl, fun h1 => ?_, fun h0 a0 a' ha0 ha' => ?_, fun rb h => ⟨rb, h, Nat.le_refl _⟩, id, F.1⟩
    · rcases hr with ⟨h, _⟩ | ⟨h, _⟩
      · exact Or.inr h
      · exact Or.inl h
    · rcases hr with ⟨_, e, he, hne⟩ | ⟨h, _⟩
      · exact ⟨e, he, hne⟩
      · exact absurd (h.symm.trans h1) (by decide)
    · rw [ha0] at ha'; cases ha'
      rcases hr with ⟨h, _⟩ | ⟨_, eof, he, hne⟩
      · exact absurd (h.symm.trans h0) (by decide)
      · exact ⟨fun _ => ⟨eof, he, hne⟩, fun _ => ⟨rfl, fun _ => ⟨eof, he, hne⟩⟩, fun hlt => absurd hlt (Nat.lt_irrefl _),
          Nat.le_refl _⟩
  refine ⟨⟨⟨gw, r, gw, hargs, rfl, B⟩, gw, r, gw, hargs, rfl, F⟩, ?eofc, gw, r, gw, hargs, rfl, hstep, B, F⟩

  case eofc =>
    intro gz' r' a0 ha hr' hr0 _ _
    simp only [List.cons.injEq, Val.ptr.injEq, and_true] at ha
    cases hr'; rw [← ha]
    rcases hr with ⟨h, _⟩ | ⟨_, eof, he, hne⟩
    · exact absurd (h.symm.trans hr0) (by decide)
    · exact ⟨eof, he, hne⟩

end Zlib.Proof

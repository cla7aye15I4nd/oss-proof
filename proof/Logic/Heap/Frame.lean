import Logic.Soundness.HeapPCM

/-!
# The canonical frame of a heaplet fragment (`Logic.Heap.Frame`)

The heaplet monoid is not cancellative: its duplicable components (`roStrs`, `blkMeta`,
`globAddrs`, `roBytes`) may be repeated by a frame, so `h • c = h • F` does not give `c = F`.
An authoritative update in Iris has to work for every frame the fragment could have, while the
facts the repository proves about memory operations are stated for one frame:

    compat h F → Holds g m (h • F) → ∃ h', compat h' F ∧ Holds g m' (h' • F).

`sharedPart h` closes the gap. It is the part of `h` a frame may repeat; adding it to any frame
of `h` gives the same heaplet (`sharedPart_op_eq`), the largest frame of `h`. A rule opens a
fragment against that frame, and may close it with any fragment compatible with it
(`Logic.own_open`): no frame-preservation argument per rule.
-/

namespace Logic

open Core Semantics Logic.Soundness

/-- The duplicable facts of `h` that a frame of `h` may repeat: those that do not clash with
something `h` owns exclusively. -/
def sharedPart (h : Heaplet) : Heaplet :=
  { Heaplet.empty with
    roStrs := fun b => match h.allocBlk b with | none => h.roStrs b | some _ => none
    blkMeta := fun b => match h.allocBlk b with | none => h.blkMeta b | some _ => none
    globAddrs := h.globAddrs
    roBytes := fun k => match h.bytes k, h.allocBlk k.1 with
      | none, none => h.roBytes k
      | _, _ => none
    blkInfo := h.blkInfo }

private theorem optOp_self_or {α : Type} (x y : Option α) (h : y = none ∨ y = x) :
    Heaplet.optOp x y = x := by
  cases x <;> rcases h with h | h <;> simp [Heaplet.optOp, h]

/-- `h` is compatible with its shared part. -/
theorem compat_sharedPart (h : Heaplet) : Heaplet.compat h (sharedPart h) := by
  refine ⟨fun _ => .inr rfl, fun _ => .inr rfl, fun b => ?_, fun b => ?_, fun _ => .inr (.inr rfl),
    fun k => ⟨?_, ?_, .inr rfl⟩,
    ⟨fun b => ⟨.inr rfl, ?_, .inr rfl, ?_, .inr rfl, .inr rfl, .inr rfl⟩, fun k => ⟨?_, .inr rfl⟩,
     fun _ => .inr (.inr rfl)⟩⟩
  all_goals simp only [sharedPart, Heaplet.empty]
  · cases h.allocBlk b <;> simp
  · cases h.allocBlk b <;> simp
  · cases h.bytes k <;> cases h.allocBlk k.1 <;> simp
  · cases h.bytes k <;> cases h.allocBlk k.1 <;> simp
  · cases h.allocBlk b <;> simp
  · cases h.allocBlk b <;> simp
  · cases h.bytes k <;> cases h.allocBlk k.1 <;> simp

/-- Adding its shared part to `h` changes nothing. -/
theorem op_sharedPart (h : Heaplet) : Heaplet.op h (sharedPart h) = h := by
  apply Heaplet.ext
  · simp [Heaplet.op, sharedPart, Heaplet.empty]
  · intro k; exact optOp_self_or _ _ (.inl rfl)
  · intro b; exact optOp_self_or _ _ (.inl rfl)
  · intro b; refine optOp_self_or _ _ ?_
    simp only [sharedPart]; cases h.allocBlk b <;> simp
  · intro b; refine optOp_self_or _ _ ?_
    simp only [sharedPart]; cases h.allocBlk b <;> simp
  · intro s; exact optOp_self_or _ _ (.inr rfl)
  · intro k; refine optOp_self_or _ _ ?_
    simp only [sharedPart]; cases h.bytes k <;> cases h.allocBlk k.1 <;> simp
  · intro b; exact optOp_self_or _ _ (.inl rfl)
  · intro b; exact optOp_self_or _ _ (.inr rfl)

private theorem agree_of_sub {α : Type} {x p c : Option α} (hp : p = none ∨ p = x)
    (h : x = none ∨ c = none ∨ x = c) : p = none ∨ c = none ∨ p = c := by
  rcases hp with rfl | rfl
  · exact .inl rfl
  · exact h

private theorem excl_of_sub {α β : Type} {x p : Option α} {c : Option β} (hp : p = none ∨ p = x)
    (h : x = none ∨ c = none) : p = none ∨ c = none := by
  rcases hp with rfl | rfl
  · exact .inl rfl
  · exact h

private theorem shared_roStrs (h : Heaplet) (b : BlockId) :
    (sharedPart h).roStrs b = none ∨ (sharedPart h).roStrs b = h.roStrs b := by
  simp only [sharedPart]; cases h.allocBlk b <;> simp

private theorem shared_blkMeta (h : Heaplet) (b : BlockId) :
    (sharedPart h).blkMeta b = none ∨ (sharedPart h).blkMeta b = h.blkMeta b := by
  simp only [sharedPart]; cases h.allocBlk b <;> simp

private theorem shared_roBytes (h : Heaplet) (k : BlockId × Nat) :
    (sharedPart h).roBytes k = none ∨ (sharedPart h).roBytes k = h.roBytes k := by
  simp only [sharedPart]; cases h.bytes k <;> cases h.allocBlk k.1 <;> simp

/-- Every frame of `h` is compatible with the shared part of `h`. -/
theorem sharedPart_compat {h c : Heaplet} (hc : Heaplet.compat h c) :
    Heaplet.compat (sharedPart h) c := by
  obtain ⟨_, _, h3, h4, h5, h6, h7, h8, h9⟩ := hc
  refine ⟨fun _ => .inl rfl, fun _ => .inl rfl, fun b => agree_of_sub (shared_roStrs h b) (h3 b),
    fun b => agree_of_sub (shared_blkMeta h b) (h4 b), h5,
    fun k => ⟨agree_of_sub (shared_roBytes h k) (h6 k).1, .inl rfl,
      excl_of_sub (shared_roBytes h k) (h6 k).2.2⟩,
    ⟨fun b => ⟨.inl rfl, .inl rfl, excl_of_sub (shared_blkMeta h b) (h7 b).2.2.1, .inl rfl,
      excl_of_sub (shared_roStrs h b) (h7 b).2.2.2.2.1, .inl rfl, .inl rfl⟩,
     fun k => ⟨.inl rfl, excl_of_sub (shared_roBytes h k) (h8 k).2⟩,
     h9⟩⟩

private theorem optOp_cancel {α : Type} {x c F : Option α} (hc : x = none ∨ c = none)
    (hF : x = none ∨ F = none) (h : Heaplet.optOp x c = Heaplet.optOp x F) : c = F := by
  cases x with
  | none => simpa [Heaplet.optOp] using h
  | some v =>
    rcases hc with hc | hc
    · cases hc
    · rcases hF with hF | hF
      · cases hF
      · rw [hc, hF]

/-- The shared part of `h` added to a frame of `h` does not depend on the frame: all frames of
`h` that compose to the same whole differ only in which duplicable facts of `h` they repeat. -/
theorem sharedPart_op_eq {h c F : Heaplet} (hc : Heaplet.compat h c) (hF : Heaplet.compat h F)
    (he : Heaplet.op h c = Heaplet.op h F) :
    Heaplet.op (sharedPart h) c = Heaplet.op (sharedPart h) F := by
  obtain ⟨c1, c2, _, _, _, c6, c7, c8, _⟩ := hc
  obtain ⟨f1, f2, _, _, _, f6, f7, f8, _⟩ := hF
  have eBytes : ∀ k, c.bytes k = F.bytes k := fun k =>
    optOp_cancel (c1 k) (f1 k) (congrFun (congrArg Heaplet.bytes he) k)
  have eRoStrs := fun b => congrFun (congrArg Heaplet.roStrs he) b
  have eBlkMeta := fun b => congrFun (congrArg Heaplet.blkMeta he) b
  have eRoBytes := fun k => congrFun (congrArg Heaplet.roBytes he) k
  apply Heaplet.ext
  · have := congrArg Heaplet.stackFuel he
    simp only [Heaplet.op] at this ⊢
    simp only [sharedPart, Heaplet.empty]
    omega
  · intro k; simpa [Heaplet.op, sharedPart, Heaplet.empty, Heaplet.optOp] using eBytes k
  · intro b
    have := optOp_cancel (c2 b) (f2 b) (congrFun (congrArg Heaplet.tokens he) b)
    simpa [Heaplet.op, sharedPart, Heaplet.empty, Heaplet.optOp] using this
  · intro b
    have e := eRoStrs b
    have hcb := (c7 b).2.2.2.1
    have hfb := (f7 b).2.2.2.1
    simp only [Heaplet.op, sharedPart] at e ⊢
    cases hab : h.allocBlk b with
    | none => simpa [hab] using e
    | some v =>
      rw [hab] at hcb hfb
      simp only [reduceCtorEq, false_or] at hcb hfb
      simp [Heaplet.optOp, hcb, hfb]
  · intro b
    have e := eBlkMeta b
    have hcb := (c7 b).2.1
    have hfb := (f7 b).2.1
    simp only [Heaplet.op, sharedPart] at e ⊢
    cases hab : h.allocBlk b with
    | none => simpa [hab] using e
    | some v =>
      rw [hab] at hcb hfb
      simp only [reduceCtorEq, false_or] at hcb hfb
      simp [Heaplet.optOp, hcb, hfb]
  · intro s; exact congrFun (congrArg Heaplet.globAddrs he) s
  · intro k
    have e := eRoBytes k
    have hcb := (c6 k).2.1
    have hfb := (f6 k).2.1
    have hca := (c8 k).1
    have hfa := (f8 k).1
    simp only [Heaplet.op, sharedPart] at e ⊢
    cases hby : h.bytes k with
    | some v =>
      rw [hby] at hcb hfb
      simp only [reduceCtorEq, false_or] at hcb hfb
      simp [Heaplet.optOp, hcb, hfb]
    | none =>
      cases hab : h.allocBlk k.1 with
      | none => simpa [hby, hab] using e
      | some v =>
        rw [hab] at hca hfa
        simp only [reduceCtorEq, false_or] at hca hfa
        simp [Heaplet.optOp, hca, hfa]
  · intro b
    have := optOp_cancel (c7 b).1 (f7 b).1 (congrFun (congrArg Heaplet.allocBlk he) b)
    simpa [Heaplet.op, sharedPart, Heaplet.empty, Heaplet.optOp] using this
  · intro b; exact congrFun (congrArg Heaplet.blkInfo he) b

/-- Adding the shared part of `h` to a frame of `h` gives a frame of `h` again, with the same
whole. -/
theorem sharedPart_frame {h F : Heaplet} (hF : Heaplet.compat h F) :
    Heaplet.compat h (Heaplet.op (sharedPart h) F) ∧
      Heaplet.op h (Heaplet.op (sharedPart h) F) = Heaplet.op h F := by
  have hp := compat_sharedPart h
  have hpF : Heaplet.compat (Heaplet.op h (sharedPart h)) F := by rw [op_sharedPart]; exact hF
  refine ⟨(Heaplet.compat_assoc _ _ _ hp hpF).2, ?_⟩
  rw [← Heaplet.op_assoc _ _ _ hp hpF, op_sharedPart]

end Logic

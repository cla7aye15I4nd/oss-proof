import C99.Proof.Mem

/-! Concrete in-bounds bytes witnessed by a successful C string scan. -/

namespace C99.Proof
open Machine

private theorem strlenAt_go_bytes (blk : Block) (lo : Nat) :
    ∀ fuel i n, blk.size - i = fuel → lo ≤ i → Mem.strlenAt.go blk lo i = some n →
      i ≤ lo + n ∧ lo + n < blk.size ∧ blk.bytes (lo + n) = .byte 0 ∧
        ∀ j, i ≤ j → j < lo + n → ∃ v : UInt8, blk.bytes j = .byte v ∧ v ≠ 0 := by
  intro fuel
  induction fuel with
  | zero =>
    intro i n hleft _ hgo
    have end_ : ¬i < blk.size := by omega
    rw [Mem.strlenAt.go] at hgo
    simp [end_] at hgo
  | succ k ih =>
    intro i n hleft hlo hgo
    have live : i < blk.size := by omega
    rw [Mem.strlenAt.go] at hgo
    simp only [live, ↓reduceDIte] at hgo
    cases read : blk.bytes i with
    | byte v =>
      rw [read] at hgo
      by_cases hz : v = 0
      · subst v
        cases hgo
        have eq : lo + (i - lo) = i := by omega
        rw [eq]
        exact ⟨Nat.le_refl _, live, read, by omega⟩
      · split at hgo
        · exact (hz (MemByte.byte.inj (by assumption))).elim
        · obtain ⟨tail, bound, nul, beforeNul⟩ := ih (i + 1) n (by omega) (by omega) hgo
          refine ⟨by omega, bound, nul, ?_⟩
          intro j ge lt
          by_cases eq : j = i
          · exact ⟨v, eq ▸ read, hz⟩
          · exact beforeNul j (by omega) lt
        · cases hgo
    | undef | ptrFrag _ _ _ | fnFrag _ _ => simp [read] at hgo

/-- A successful scan reads exactly a non-NUL prefix and its terminating zero. -/
theorem strlenAt_bytes {m : Mem} {b : BlockId} {off : Int64} {n : Nat}
    (scan : m.strlenAt b off = some n) :
    ∃ bytes : List UInt8, bytes.length = n ∧ (∀ c ∈ bytes, c ≠ 0) ∧
      m.readBytes b off (n + 1) = some ((bytes ++ [0]).map MemByte.byte) := by
  cases hb : m.blocks b with
  | none => simp [Mem.strlenAt, hb] at scan
  | some blk =>
    unfold Mem.strlenAt at scan
    simp only [hb, bind, Option.bind_some] at scan
    dsimp only [guard, bind, Option.bind, Pure.pure] at scan
    by_cases valid : (0 ≤ off.toInt && off.toInt.toNat ≤ blk.size) = true
    case neg =>
      have hf := Bool.eq_false_iff.mpr valid
      simp only [hf, Bool.false_eq_true, ↓reduceIte, failure, Alternative.failure] at scan
      cases scan
    simp only [valid, ↓reduceIte] at scan
    have nonneg : 0 ≤ off.toInt := by simpa using (Bool.and_eq_true _ _).mp valid |>.1
    obtain ⟨_, bound, nul, beforeNul⟩ :=
      strlenAt_go_bytes blk off.toInt.toNat _ _ _ rfl (Nat.le_refl _) scan
    have bounds : Mem.inBounds blk off (n+1) = true := by
      apply inBounds_iff.mpr
      exact ⟨nonneg, by omega⟩
    let byteAt (j : Nat) : UInt8 := match blk.bytes (off.toInt.toNat + j) with
      | .byte v => v
      | _ => 0
    let bytes := (List.range n).map byteAt
    refine ⟨bytes, by simp [bytes], ?_, ?_⟩
    · intro c hc
      obtain ⟨j, mem, rfl⟩ := List.mem_map.mp hc
      have lt := List.mem_range.mp mem
      obtain ⟨v, read, nz⟩ := beforeNul (off.toInt.toNat+j) (by omega) (by omega)
      unfold byteAt
      rw [read]
      exact nz
    · simp only [Mem.readBytes, hb, bounds, guard, bind, Option.bind_some, pure, ↓reduceIte]
      simp only [bytes, List.range_succ, List.map_append, List.map_cons, List.map_nil,
        List.map_map, Function.comp_def]
      simp only [Option.some.injEq]
      congr 1
      · apply List.map_congr_left
        intro j mem
        have lt := List.mem_range.mp mem
        obtain ⟨v, read, _⟩ := beforeNul (off.toInt.toNat+j) (by omega) (by omega)
        unfold byteAt
        rw [read]
      · rw [nul]

end C99.Proof

import Zlib.Proof.Gzwrite.Zero.CompPre

/-! # `next_in` / `avail_in` after `gz_comp(state, Z_NO_FLUSH)` (`Zlib.Proof.GzwriteZeroAfterComp`) -/

namespace Zlib.Proof
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzwrite Zlib.Proof.GzlibCore

theorem gzw_int64_ofNat_eq_ofInt (n : Nat) : Int64.ofNat n = Int64.ofInt (n : Int) :=
  congrArg Int64.ofBitVec (BitVec.ofInt_natCast 64 n).symm

/-- From the frozen `gz_comp` post: the `in`-buffer clause at the post-state (the `in` block unchanged), `size`
kept, and `avail_in = 0` on success. -/
theorem gzw_inClause_after_comp {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m1 : Mem} {os1 : OSState} {gz ib : BlockId} {sz o a : Nat} {r : BitVec 32} {m2 : Mem} {os2 : OSState}
    {blk1 : Block}
    (hpo : GzCompPost prog gEnv m0 os0 m1 os1 [.ptr gz 0, .int .i32 0] (.int .i32 r) m2 os2)
    (hsz : readNatField? prog.tags m1 (.ptr gz 0) "gz_state" "size" = some sz) (hpos : 0 < sz)
    (hni : readField? prog.tags m1 (.ptr gz 136) "z_stream_s" "next_in" = some (.ptr ib (Int64.ofNat o)))
    (hav : readNatField? prog.tags m1 (.ptr gz 136) "z_stream_s" "avail_in" = some a)
    (hle : o + a ≤ 2 * sz) (hsz32 : sz < 2 ^ 32)
    (_hb1 : m1.blocks ib = some blk1) (hb2 : m2.blocks ib = some blk1)
    (hbytes : ∀ j < a, ∃ u : UInt8, blk1.bytes (o + j) = .byte u) :
    ∃ nI' a', readField? prog.tags m2 (.ptr gz 136) "z_stream_s" "next_in" = some nI' ∧
      readNatField? prog.tags m2 (.ptr gz 136) "z_stream_s" "avail_in" = some a' ∧ a' ≤ a ∧
      ((a' = 0 ∧ (nI' = .null ∨ ∃ o' ≤ 2 * sz, nI' = .ptr ib (Int64.ofNat o'))) ∨
        (∃ o' : Nat, nI' = .ptr ib (Int64.ofNat o') ∧ o' + a' ≤ 2 * sz ∧
          ∀ j < a', ∃ u : UInt8, blk1.bytes (o' + j) = .byte u)) ∧
      readNatField? prog.tags m2 (.ptr gz 0) "gz_state" "size" = some sz ∧
      (r.toInt = 0 → a' = 0 ∧ nI' = .ptr ib (Int64.ofNat (o + a))) := by
  obtain ⟨gwX, flush, r', gwX', hargs, hrv, _, _, _, _, _, hcl, hP⟩ := hpo
  simp only [List.cons.injEq, Val.ptr.injEq, and_true, Val.int.injEq, true_and] at hargs
  obtain ⟨hgX, hfl⟩ := hargs
  have hfl' : flush = 0 := (eq_of_heq hfl).symm
  subst hfl' hgX
  have hr' : r' = r := by cases hrv; rfl
  subst hr'
  obtain ⟨_, hsz2, _, nI', a', hni2, hav2, hle', heq, hlt, hdr⟩ := hcl sz _ a hsz hpos hni hav
  have hg' := hP.2.2.2.1
  rw [hg'] at hni2 hav2 hsz2
  have ho : (Int64.ofNat o).toInt = (o : Int) := gzw_int64_ofNat_toInt (by omega)
  refine ⟨nI', a', hni2, hav2, hle', ?_, hsz2, fun h0 => ?_⟩
  · by_cases hea : a' = a
    · rw [heq hea]
      by_cases ha0 : a = 0
      · exact Or.inl ⟨by omega, Or.inr ⟨o, by omega, rfl⟩⟩
      · exact Or.inr ⟨o, rfl, by omega, fun j hj => hbytes j (by omega)⟩
    · obtain ⟨ib', ioff, hp1, hp2, hrd⟩ := hlt (by omega)
      injection hp1 with e1 e2
      subst e1 e2
      have hnI : nI' = .ptr ib (Int64.ofNat (o + (a - a'))) := by
        rw [hp2, ho, gzw_int64_ofNat_eq_ofInt]; congr 2; omega
      rcases hrd with h0 | ⟨b, off, blk, hp, hb, _, hby⟩
      · exact Or.inl ⟨h0, Or.inr ⟨o + (a - a'), by omega, hnI⟩⟩
      · rw [hnI] at hp
        injection hp with e3 e4
        subst e3 e4
        rw [hb2] at hb; cases hb
        refine Or.inr ⟨o + (a - a'), hnI, by omega, fun j hj => ?_⟩
        have := hby j hj
        rwa [gzw_int64_ofNat_toInt (by omega), Int.toNat_natCast] at this
  · have ha' : a' = 0 := hdr (by decide) h0
    subst ha'
    by_cases ha0 : a = 0
    · subst ha0; exact ⟨rfl, by rw [heq rfl, Nat.add_zero]⟩
    · obtain ⟨ib', ioff, hp1, hp2, _⟩ := hlt (by omega)
      injection hp1 with e1 e2
      subst e1 e2
      exact ⟨rfl, by rw [hp2, ho, gzw_int64_ofNat_eq_ofInt]; congr 2⟩

end Zlib.Proof

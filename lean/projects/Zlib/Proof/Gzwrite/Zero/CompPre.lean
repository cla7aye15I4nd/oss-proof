import Zlib.Proof.Gzwrite.Zero.LI

/-! # `gz_comp(state, Z_NO_FLUSH)` precondition from the `GZ_WRITE` invariant (`Zlib.Proof.GzwriteZeroCompPre`) -/

namespace Zlib.Proof
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzwrite Zlib.Proof.GzlibCore

theorem gzw_int64_ofNat_toInt {a : Nat} (ha : a < 2 ^ 63) : (Int64.ofNat a).toInt = (a : Int) := by
  change (BitVec.ofNat 64 a).toInt = (a : Int)
  rw [← BitVec.ofInt_natCast, BitVec.toInt_ofInt]
  exact Int.bmod_eq_of_le (by omega) (by omega)

/-- `next_in` points at an initialised slice `[o, o + a)` of the `in` buffer: `GzCompPre` with `Z_NO_FLUSH`. -/
theorem gzw_compPre_of {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0)
    {m : Mem} {os : OSState} {gw : GzWitness} {ib : BlockId} {sz o a : Nat}
    (hpre : GzWriteStepPreCore false prog gEnv m0 os0 m os gw)
    (hsz : readNatField? prog.tags m (.ptr gw.gzBid 0) "gz_state" "size" = some sz) (hpos : 0 < sz)
    (hin : readField? prog.tags m (.ptr gw.gzBid 0) "gz_state" "in" = some (.ptr ib 0))
    (hni : readField? prog.tags m (.ptr gw.gzBid 136) "z_stream_s" "next_in" = some (.ptr ib (Int64.ofNat o)))
    (hav : readNatField? prog.tags m (.ptr gw.gzBid 136) "z_stream_s" "avail_in" = some a)
    (hle : o + a ≤ 2 * sz)
    (hbytes : ∀ blk, m.blocks ib = some blk → ∀ j < a, ∃ u : UInt8, blk.bytes (o + j) = .byte u) :
    GzCompPre prog gEnv m0 os0 m os [.ptr gw.gzBid 0, .int .i32 0] := by
  have hpre0 := hpre
  obtain ⟨hlib, hinv, hmode, hfresh, hsv, _⟩ := hpre0
  obtain ⟨hinw, inBlk, hin_m, _, _, hin_sz⟩ := gzw_in_of_field hinv hmode hsz hpos hin
  have hnd := hinv.1
  have hsz32 : sz < 2 ^ 32 := readNatField?_u32_lt (gzStateLayoutOK_of_init h) rfl
    (by gz_schema_field_tac : gzStateSchema.field? "size" = some _) rfl hsz
  have ho : (Int64.ofNat o).toInt = (o : Int) := gzw_int64_ofNat_toInt (by omega)
  have hib_own : ib ∈ gw.ownedList := by simp [GzWitness.ownedList, hinw]
  refine ⟨gw, 0, rfl, hpre, by decide, by decide, Or.inr ⟨sz, _, a, hsz, hpos, hni, hav, ?_, ?_⟩⟩
  · by_cases ha : a = 0
    · exact Or.inl ha
    · refine Or.inr ⟨ib, Int64.ofNat o, inBlk, rfl, hin_m, ?_, fun i hi => ?_⟩
      · simp only [Mem.inBounds, ho, Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨by omega, by rw [Int.toNat_natCast]; omega⟩
      · rw [ho, Int.toNat_natCast]; exact hbytes inBlk hin_m i hi
  · intro b hb hS
    simp only [PtrBlock, Option.some.injEq] at hb
    subst hb
    have hne : ∀ x, x ∈ ({ gw with in? := none } : GzWitness).ownedList → x ≠ ib := fun x hx => gzw_ne_in hnd hinw hx
    rcases hS with e | e | e | e | e | e | e
    · exact hne gw.gzBid (by simp [GzWitness.ownedList]) e.symm
    · exact hne gw.pathBid (by simp [GzWitness.ownedList]) e.symm
    · exact hne ib (by simp [GzWitness.ownedList, e]) rfl
    · exact (hfresh ib hib_own).2 (e.trans hlib.2.2.errnoBlkEq)
    · exact (hsv ib e).1 hib_own
    · exact hne ib (by simp [GzWitness.ownedList, e]) rfl
    · exact hne ib (by simp [GzWitness.ownedList, e]) rfl

end Zlib.Proof

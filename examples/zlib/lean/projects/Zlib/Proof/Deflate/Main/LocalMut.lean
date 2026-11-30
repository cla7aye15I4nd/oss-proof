import Zlib.Proof.Deflate.Main.Trl.Local

/-!
# `deflate()` — a single-field state write as a `DMLocal` step, with the rest predicate at the target given
(`Zlib.Proof.DeflateMainLocalMut`): for writes of rest-predicate fields (`status`, `last_flush`).
-/

namespace Zlib.Proof.DeflateMain

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate Zlib.Proof Zlib.Proof.DeflateMainTrl

theorem dm_local_mut' {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {mA mB : Mem} {os : OSState}
    {sb : BlockId} {soff : Int64} {dw : DeflateWitness} {lo hi : Nat} (fx : String)
    (hlibA : LibGlobalsOk prog gEnv m0 os0 mA os) (hinvA : DeflateStateInv prog.tags gEnv mA (.ptr sb soff) dw)
    (hfresh : (m0.blocks dw.stBid).isNone = true)
    (hmut : MemMutRange mA mB dw.stBid lo hi) (hinvB : DeflateStateInv prog.tags gEnv mB (.ptr sb soff) dw)
    (hT : ∀ fld, fld ≠ fx → readField? prog.tags mB (.ptr dw.stBid 0) "internal_state" fld =
      readField? prog.tags mA (.ptr dw.stBid 0) "internal_state" fld)
    (hslB : DeflateRestSlack prog.tags mB dw) (hgz : "gzhead" ≠ fx)
    (hwr : ∀ w, readIntField? prog.tags mA (.ptr dw.stBid 0) "internal_state" "wrap" = some w → w ≠ 0 →
      ∃ w', readIntField? prog.tags mB (.ptr dw.stBid 0) "internal_state" "wrap" = some w' ∧ w' ≠ 0) :
    DMLocal prog gEnv m0 os0 mA mB os sb soff dw := by
  have hstO : dw.stBid ∈ dw.ownedList := by simp [DeflateWitness.ownedList]
  obtain ⟨stblk, hstb, hstk, _⟩ := hinvA.owned_heap dw.stBid hstO
  have hle0 := LocalEffect.of_memMutRange (os := os) hmut (by simp [hstb])
  have hlibB := LocalEffect.to_libGlobalsOk hlibA hle0 (fun b hb _ => ⟨fun ht => (by
      rcases ht with ⟨r, hr, h1⟩
      simp only [List.mem_singleton] at hr; subst hr; dsimp only at h1; subst h1
      rw [Option.isNone_iff_eq_none.mp hfresh] at hb; simp at hb), id, id⟩)
  have hfp : FramePreserved mA mB (fun b => b = dw.stBid ∨ b = dw.pbufBid) :=
    ⟨fun b _ hna => hmut.2.1 b (fun e => hna (Or.inl e)),
     fun b blk hn hs hna => by rw [hmut.2.1 b (fun e => hna (Or.inl e)), hn] at hs; cases hs⟩
  refine ⟨hlibB, hinvB, hslB, hT "gzhead" hgz, hwr, localEffect_tighten_gen hle0 hfp,
    ⟨hmut.1, fun b blk hb hk => ?_⟩⟩
  have hbne : b ≠ dw.stBid := fun e => by subst e; rw [hstb] at hb; cases hb; rw [hstk] at hk; cases hk
  exact ⟨fun _ => (hmut.2.1 b hbne).trans hb, blk, (hmut.2.1 b hbne).trans hb, hk⟩

end Zlib.Proof.DeflateMain

import Zlib.Proof.Gzread.Rd.Loop.Loop35

/-! # `gz_read` loop, `COPY` arm: the precondition `GzLoadPre` of `gz_load(state, buf, n, &n)`
(`Zlib.Proof.GzreadRdLoop36`) -/

namespace Zlib.Proof.GzreadRd
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof Zlib.Proof.GzlibCore
set_option maxRecDepth 200000

theorem gzrd_load_pre {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {bb : BlockId} {boff : Int64}
    {len0 : BitVec 64} {bid : BlockId} {m2 : Mem} {os2 : OSState} {gw2 : GzWitness}
    {mR : Mem} {os1 : OSState} {gw1 : GzWitness} {got lenC : BitVec 64} {boffC : Int64} {r : BitVec 32}
    (H : GzrdReadHead prog gEnv m0 os0 bb boff len0 bid m2 os2 gw2 mR os1 gw1 got lenC boffC)
    (hrl : r.toNat ≤ lenC.toNat) (hB : GzrdBigArm prog.tags mR gw1.gzBid 1 r) :
    GzLoadPre prog gEnv m0 os0 mR os1 [.ptr gw1.gzBid 0, .ptr bb boffC, .int .u32 r, .ptr bid 0] := by
  obtain ⟨S, _, _, _, _, _, _, _, _, _, hwr, hd, hslot, _⟩ := H
  obtain ⟨_, hhow, sz, hsz, hszp, _⟩ := hB
  obtain ⟨sblk, hsb, hsr, hsk, hsal, hsin⟩ := hslot
  have hne_own : ∀ b ∈ gw1.ownedList, bid ≠ b := fun b hb he => by
    obtain ⟨blk, h1, h2, _⟩ := S.2.1.owned_heap b hb
    subst he; rw [hsb] at h1; cases h1; rw [hsk] at h2; cases h2
  have hmem : ∀ b, (b = gw1.gzBid ∨ b = gw1.pathBid ∨ gw1.msg? = some b ∨
      b ∈ GzWitness.streamOwnedList gw1.stream? ∨ gw1.in? = some b ∨ gw1.out? = some b) → b ∈ gw1.ownedList := by
    intro b hb
    simp only [GzWitness.ownedList, List.mem_cons, List.mem_append, Option.mem_toList]
    rcases hb with h | h | h | h | h | h <;> simp [h]
  have hgzne : bid ≠ gw1.gzBid := hne_own _ (hmem _ (Or.inl rfl))
  obtain ⟨eblk, heb, _, _, _, hek⟩ := S.1.2.2.errnoValid
  have herr : bid ≠ os1.errnoBlk := fun he => by
    subst he; rw [hsb] at heb; cases heb; rw [hsk] at hek; cases hek
  have hstr : ∀ b, os1.strerrorBlk = some b → bid ≠ b := fun b hb he => by
    obtain ⟨_, _, _, blk, h1, h2, _⟩ := S.2.2.2.2.1 b hb
    subst he; rw [hsb] at h1; cases h1; rw [hsk] at h2; cases h2
  obtain ⟨b', o', blk, hp, hbb, hrw, hin⟩ := hwr
  cases hp
  have hbbne : bb ≠ bid := fun h => hd (Or.inr (Or.inr (Or.inr h)))
  obtain ⟨size, how, eof, a, hsz', hhow', he, ha, _, _, _, h1⟩ := gzrd_readFields S.2.1 S.2.2.1
  rw [hhow] at hhow'; cases hhow'
  have ha0 : a = 0 := h1 rfl
  subst ha0
  refine ⟨gw1, .ptr bb boffC, r, .ptr bid 0, bid, 0, rfl, S, rfl,
    ⟨bid, 0, sblk, rfl, hsb, hsr, by rw [sizeofTy_int]; exact hsin, by rw [alignofTy_int]; exact hsal⟩,
    hne_own _ (hmem _ (Or.inr (Or.inl rfl))), fun mb hm => hne_own _ (hmem _ (Or.inr (Or.inr (Or.inl hm)))),
    herr, hstr, fun b hb => hne_own _ (hmem _ (Or.inr (Or.inr (Or.inr (Or.inl hb))))),
    fun b hb => hne_own _ (hmem _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hb)))))),
    fun b hb => hne_own _ (hmem _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hb)))))),
    fun _ => rfl, ⟨bb, boffC, blk, rfl, hbb, hrw, ?_⟩, ?_, fun he => absurd he hgzne, ?_,
    fun he => absurd he hgzne, fun e' he' _ => by rw [he] at he'; cases he'; exact ha, ⟨sz, hsz, hszp⟩⟩
  · simp only [Mem.inBounds, Bool.and_eq_true, decide_eq_true_eq] at hin ⊢
    exact ⟨hin.1, Nat.le_trans (Nat.add_le_add_left hrl _) hin.2⟩
  · intro b hb
    simp only [PtrBlock, Option.some.injEq] at hb
    subst hb
    intro hc
    apply hd
    rcases hc with h | h | h | h | h | h
    · exact Or.inl (hmem _ (Or.inl h))
    · exact Or.inl (hmem _ (Or.inr (Or.inl h)))
    · exact Or.inl (hmem _ (Or.inr (Or.inr (Or.inl h))))
    · exact Or.inl (hmem _ (Or.inr (Or.inr (Or.inr (Or.inl h)))))
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
  · intro b hb
    simp only [PtrBlock, Option.some.injEq] at hb
    subst hb
    exact hbbne

end Zlib.Proof.GzreadRd

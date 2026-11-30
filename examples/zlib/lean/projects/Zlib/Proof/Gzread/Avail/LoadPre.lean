import Zlib.Proof.Gzread.Avail.VC3

/-! # `gz_avail`: `GzLoadPre` for `gz_load(state, state->in + have, state->size - have, &got)`
(`Zlib.Proof.GzreadAvailLoadPre`) -/

namespace Zlib.Proof
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof.GzlibCore
set_option maxRecDepth 200000

/-- With `state->eof == 0`, `size > 0` and a stack cell for `got`, any in-bounds slice
`[a, a + len)` of the `in` buffer is a valid `gz_load` target. -/
theorem gzAvail_loadPre {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m : Mem} {os : OSState} {gw : GzWitness} {sz a : Nat} {len : BitVec 32} {bid : BlockId}
    (hstep : GzReadStepPre prog gEnv m0 os0 m os gw)
    (hszf : readNatField? prog.tags m (.ptr gw.gzBid 0) "gz_state" "size" = some sz) (hszpos : 0 < sz)
    (heof : readIntField? prog.tags m (.ptr gw.gzBid 0) "gz_state" "eof" = some 0)
    (ha : a + len.toNat ≤ sz) (ha63 : a < 2 ^ 63)
    (hcell : TypedCell prog.tags m (.ptr bid 0) (.int .u32))
    (hbk : ∃ blk, m.blocks bid = some blk ∧ blk.kind = .stack) :
    ∃ inBid, gw.in? = some inBid ∧
      readField? prog.tags m (.ptr gw.gzBid 0) "gz_state" "in" = some (.ptr inBid 0) ∧
      GzLoadPre prog gEnv m0 os0 m os [.ptr gw.gzBid 0, .ptr inBid (Int64.ofNat a), .int .u32 len, .ptr bid 0] := by
  have hstep0 := hstep
  obtain ⟨hlib, hinv, hmode, hfresh, hstrv, hsafe⟩ := hstep
  have hinv0 := hinv
  rcases hinv with ⟨hnd, _, _, _, mode, _, size, _, _, _, _, _, _, _, _, _, _,
    f1, _, f3, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hread, _⟩
  rw [hszf] at f3; cases f3
  have hm7 : mode = 7247 := by rw [hmode] at f1; cases f1; rfl
  obtain ⟨_, inBid, _, _, inBlk, _, hinw, _, _, hin_m, hin_k, hin_p, hin_sz, _, hin_f, _⟩ := hread ⟨hszpos, hm7⟩
  obtain ⟨sblk, hsb, hsk⟩ := hbk
  have hbne : ∀ b ∈ gw.ownedList, bid ≠ b := fun b hb he => by
    obtain ⟨blk, hblk, hk, _⟩ := hinv0.owned_heap b hb
    subst he; rw [hsb] at hblk; cases hblk; rw [hsk] at hk; cases hk
  have hbe : bid ≠ os.errnoBlk := fun he => by
    obtain ⟨eblk, heb, _, _, _, hek⟩ := hlib.2.2.errnoValid
    rw [← he, hsb] at heb; cases heb; rw [hsk] at hek; cases hek
  have hbs : ∀ b, os.strerrorBlk = some b → bid ≠ b := fun b hs he => by
    obtain ⟨_, _, _, blk, hblk, hk, _⟩ := hstrv b hs
    rw [← he, hsb] at hblk; cases hblk; rw [hsk] at hk; cases hk
  have hnd' : (gw.gzBid :: gw.pathBid :: (gw.msg?.toList ++ gw.in?.toList ++ gw.out?.toList ++
      GzWitness.streamOwnedList gw.stream?)).Nodup := hnd
  have hinmem : inBid ∈ gw.ownedList := by simp [GzWitness.ownedList, hinw]
  obtain ⟨_, hing, hinmsg⟩ := gw_owned_other_ne hnd (b := inBid) (by simp [hinw])
  have hinp : inBid ≠ gw.pathBid := fun he => (List.nodup_cons.mp (List.nodup_cons.mp hnd').2).1 (by
    rw [← he]; simp [hinw])
  have hins : inBid ∉ GzWitness.streamOwnedList gw.stream? := fun hm =>
    (List.nodup_append.mp (List.nodup_cons.mp (List.nodup_cons.mp hnd').2).2).2.2 inBid (by simp [hinw]) inBid hm rfl
  have hine : inBid ≠ os.errnoBlk := by rw [hlib.2.2.errnoBlkEq]; exact (hfresh inBid hinmem).2
  refine ⟨inBid, hinw, hin_f, gw, .ptr inBid (Int64.ofNat a), len, .ptr bid 0, bid, 0, rfl, hstep0, rfl, hcell,
    hbne _ (by simp [GzWitness.ownedList]), fun mb hm => hbne mb (by simp [GzWitness.ownedList, hm]), hbe, hbs,
    fun b hb => hbne b (by simp [GzWitness.ownedList, hb]), fun b hb => hbne b (by simp [GzWitness.ownedList, hb]),
    fun b hb => hbne b (by simp [GzWitness.ownedList, hb]),
    fun he => absurd he (hbne _ (by simp [GzWitness.ownedList])),
    ⟨inBid, Int64.ofNat a, inBlk, rfl, hin_m, hin_p, inBounds_ofNat (Nat.le_trans ha hin_sz) ha63⟩,
    fun b hb hP => ?_, fun he => absurd he (hbne _ (by simp [GzWitness.ownedList])),
    fun b hb hP => ?_, fun he => absurd he (hbne _ (by simp [GzWitness.ownedList])),
    fun e he hne => by rw [heof] at he; cases he; exact absurd rfl hne, ⟨sz, hszf, hszpos⟩⟩
  · cases hb
    rcases hP with h1 | h1 | h1 | h1 | h1 | h1
    · exact hing h1
    · exact hinp h1
    · exact hinmsg h1
    · exact hins h1
    · exact hine h1
    · exact (hstrv inBid h1).1 hinmem
  · cases hb
    exact hbne inBid hinmem hP.symm

end Zlib.Proof

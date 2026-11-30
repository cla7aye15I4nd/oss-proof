import Zlib.Proof.Gzread.Rd.Skip.Basic
import Zlib.Proof.Gzread.PostsCoh

/-! # `gz_fetch` with the frozen field type, from the closed coherent spec (`Zlib.Proof.GzreadApiFrozenFT`) -/

namespace Zlib.Proof.GzreadApi
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof Zlib.Proof.GzlibCore Zlib.Proof.GzreadRd
set_option maxRecDepth 200000

theorem gzra_fetchFrozen_stack {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m_clean m m' : Mem} {os os' : OSState} {args : List Val} {rv : Val} {bs : List BlockId}
    (_hslot : StackSlotExt bs m_clean m) (_hp : GzFetchPre prog gEnv m0 os0 m_clean os args)
    (hpo : FrozenGzFetchPost prog gEnv m0 os0 m os args rv m' os') :
    m.nextBlock ≤ m'.nextBlock ∧
    (∀ b ∈ bs, ∀ blk, m.blocks b = some blk → blk.kind = .stack → m'.blocks b = some blk) ∧
    (∀ b blk, m.blocks b = some blk → blk.kind = .stack →
      ∃ blk', m'.blocks b = some blk' ∧ blk'.kind = .stack) := by
  obtain ⟨_, _, _, _, F⟩ := hpo
  have hs := F.1.2.2.2.2.2.2.2.2.2.2.2.1
  exact ⟨hs.1, fun x _ blk hbm hk => (hs.2 x blk hbm hk).1 id, fun x blk hbm hk => (hs.2 x blk hbm hk).2⟩

theorem gzra_fetchFrozen_drop {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m_clean m m_after : Mem} {os os' : OSState} {args : List Val} {rv : Val} {bs : List BlockId}
    (hslot : StackSlotExt bs m_clean m)
    (hstk : ∀ x ∈ bs, ∀ b0, m.blocks x = some b0 → b0.kind = .stack → m_after.blocks x = some b0)
    (hp : GzFetchPre prog gEnv m0 os0 m_clean os args)
    (hpo : FrozenGzFetchPost prog gEnv m0 os0 m os args rv m_after os') :
    FrozenGzFetchPost prog gEnv m0 os0 m_clean os args rv (dropBlks m_after bs) os' := by
  obtain ⟨gwP, hargsP, hstP, _⟩ := hp
  have hlib0 := hstP.1
  obtain ⟨⟨gw, r, gw', hargs, hrv, hr, hpos, hskip, hinvI, hhave, hb1, hb2, hstep⟩, gwF, gwF', hargsF, F⟩ := hpo
  have e1 : gw.gzBid = gwP.gzBid := by
    rw [hargsP] at hargs; simp only [List.cons.injEq, Val.ptr.injEq, and_true] at hargs; exact hargs.symm
  obtain ⟨pblk, hpb, _⟩ := hstP.2.1.owned_heap gwP.gzBid (by simp [GzWitness.ownedList])
  have hgz_n : gw.gzBid ∉ bs := e1 ▸ hslot.not_mem_of_isSome (by rw [hpb]; rfl)
  have hA : m.blocks gw.gzBid = m_clean.blocks gw.gzBid := hslot.agree _ hgz_n
  obtain ⟨gblk, hgb, hgk, _⟩ := hstep.2.2.2.2.1.owned_heap gw'.gzBid (by simp [GzWitness.ownedList])
  have hgz'_n : gw'.gzBid ∉ bs := (hslot.drop_blocks_eq_of_nonStack hstk hgb (by rw [hgk]; decide)).1
  have hD := dropBlks_blocks_not_mem m_after bs hgz'_n
  refine ⟨⟨gw, r, gw', hargs, hrv, hr, ?_, ?_, ?_, ?_, hb1, hb2, hstep.drop hslot hstk hlib0⟩, gwF, gwF', hargsF,
    F.drop hslot hstk hlib0⟩
  · rw [readIntField?_congr_block prog.tags hD, hpos, readIntField?_congr_block prog.tags hA]
  · rw [readIntField?_congr_block prog.tags hD, hskip, readIntField?_congr_block prog.tags hA]
  · intro xPos hx hlt
    exact hslot.drop_gzStateInvBase hstk (hinvI xPos (by rw [readIntField?_congr_block prog.tags hA]; exact hx) hlt)
  · intro h0 hr0 h0'
    rcases hhave (by rw [readNatField?_congr_block prog.tags hA]; exact h0) hr0
        (by rw [readNatField?_congr_block prog.tags hD] at h0'; exact h0') with ⟨⟨eof, he, hne⟩, hai⟩ | hb
    · exact Or.inl ⟨⟨eof, by rw [readIntField?_congr_block prog.tags hD]; exact he, hne⟩,
        by rw [readNatField?_congr_block prog.tags hD]; exact hai⟩
    · exact Or.inr hb

/-- `gz_fetch` with the frozen field type of `FrozenGzreadSpecs`, from a coherent spec. -/
noncomputable def gzraFetchSpecFrozen {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {userExt : ExtHandler}
    (S : FrozenCallSafeSpec prog zlibPointerConfig (zlibExt userExt) gzreadTU_fn_gz_fetch
      (GzFetchPre prog gEnv m0 os0) (Zlib.Proof.Gzread.FrozenGzFetchPostCoh prog gEnv m0 os0)) :
    FrozenCallSafeSpec prog zlibPointerConfig (zlibExt userExt) gzreadTU_fn_gz_fetch
      (GzFetchPre prog gEnv m0 os0) (FrozenGzFetchPost prog gEnv m0 os0) :=
  gzrdWeakenPostPre S (fun _ _ _ _ _ _ hp hq => Zlib.Proof.Gzread.frozenGzFetchPost_of_coh hp hq)
    (fun hslot hp hpo => gzra_fetchFrozen_stack hslot hp hpo)
    (fun hslot hp hpo => gzra_fetchFrozen_drop hslot (gzra_fetchFrozen_stack hslot hp hpo).2.1 hp hpo)

end Zlib.Proof.GzreadApi

import Zlib.Proof.GzwriteWrTop

/-! # `gz_write`, small-write branch: the head relation and the narrowed iteration hypothesis
(`Zlib.Proof.GzwriteWrSmallP`)

`GzwwSmallP`: at the loop head (`buf`, `len` registers) `0 < len ≤ put < size`, `skip = 0`,
`len ≤ GZ_OFF_MAX - x.pos`, `buf = buf0 + (put - len)` readable for `len` bytes, and for every witness of the loop
entry a coherent step to the head with the tight input clause and `buf` disjoint from the library blocks.
`gzww_small_of_body hW3 HB`: `GzwwBranchHyp true` from one iteration (`GzwwSmallBodyHyp`). -/

namespace Zlib.Proof.GzwriteWr
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzwrite Zlib.Proof Zlib.Proof.GzlibCore

/-- The user buffer across a write step: unchanged, readable, disjoint from the new library blocks. -/
theorem gzww_buf_frame {c : Bool} {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m m' : Mem} {os os' : OSState} {gw gw' : GzWitness} {b : Val} {n : Nat}
    (S : GzWriteStepPostCore c prog gEnv m0 os0 m os gw m' os' gw') (hrd : Readable m b n)
    (hd : DisjointFrom b (fun x => x ∈ gw.ownedList ∨ x = os.errnoBlk ∨ os.strerrorBlk = some x)) :
    Readable m' b n ∧ DisjointFrom b (fun x => x ∈ gw'.ownedList ∨ x = os'.errnoBlk ∨ os'.strerrorBlk = some x) := by
  obtain ⟨bb, off, blk, rfl, hb, hin, hby⟩ := hrd
  obtain ⟨_, herr, _, _, _, _, _, _, hnew, _, hstr2, hfp, _⟩ := S
  have hd0 := hd bb rfl
  have hown : bb ∉ gw'.ownedList := fun h1 => by
    by_cases h2 : bb ∈ gw.ownedList
    · exact hd0 (Or.inl h2)
    · have := hnew bb h1 h2; rw [hb] at this; cases this
  have hstr : os'.strerrorBlk ≠ some bb := fun h1 => by
    rcases hstr2 bb h1 with h2 | h2
    · exact hd0 (Or.inr (Or.inr h2))
    · rw [hb] at h2; cases h2
  have hbe : m'.blocks bb = m.blocks bb := hfp.1 bb (by rw [hb]; rfl) (by
    rintro (h1 | h1 | h1 | h1 | h1)
    · exact hd0 (Or.inl h1)
    · exact hown h1
    · exact hd0 (Or.inr (Or.inl h1))
    · exact hd0 (Or.inr (Or.inr h1))
    · exact hstr h1)
  refine ⟨⟨bb, off, blk, rfl, hbe.trans hb, hin, hby⟩, fun x hx => ?_⟩
  simp only [PtrBlock, Option.some.injEq] at hx
  subst hx
  rintro (h1 | h1 | h1)
  · exact hown h1
  · exact hd0 (Or.inr (Or.inl (h1.trans herr)))
  · exact hstr h1

/-- `hW3` at a write-step pre-state. -/
theorem gzww_tight_of_step {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (hW3 : GzwwW3 prog gEnv)
    {m : Mem} {os : OSState} {gw : GzWitness} (hstep : GzWriteStepPre prog gEnv m0 os0 m os gw) :
    GzwwTight prog.tags m gw.gzBid := by
  intro sz hsz hpos
  obtain ⟨inBid, inBlk, hinw, hb, _, _⟩ := gzww_inClause_of_inv hstep.2.1 hstep.2.2.1 hsz hpos
  obtain ⟨nextIn, availIn, hni, hav, hc⟩ := hW3 m gw hstep.2.1 hstep.2.2.1 sz hsz hpos inBid inBlk hinw hb
  refine ⟨nextIn, availIn, hni, hav, ?_⟩
  rcases hc with ⟨h0, _⟩ | ⟨o, rfl, ho, _⟩
  · exact Or.inl h0
  · exact Or.inr ⟨inBid, o, rfl, by omega⟩

/-- Head relation of the small-write loop. -/
def GzwwSmallP (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) : GzwwHeadRel :=
  fun gz b0 put mm osm b l m os =>
    l ≠ 0 ∧ l.toNat ≤ put.toNat ∧
    (∃ sz, readNatField? prog.tags mm (.ptr gz 0) "gz_state" "size" = some sz ∧ put.toNat < sz ∧
      readNatField? prog.tags m (.ptr gz 0) "gz_state" "size" = some sz) ∧
    readIntField? prog.tags m (.ptr gz 0) "gz_state" "skip" = some 0 ∧
    (∃ p, readIntField? prog.tags m (.ptr gz 0) "gzFile_s" "pos" = some p ∧ 0 ≤ p ∧
      (l.toNat : Int) ≤ 2 ^ 63 - 1 - p) ∧
    (∃ (bb : BlockId) (off : Int64), b0 = .ptr bb off ∧ 0 ≤ off.toInt ∧ off.toInt + (put.toNat : Int) < 2 ^ 63 ∧
      b = .ptr bb (Int64.ofInt (off.toInt + ((put.toNat - l.toNat : Nat) : Int)))) ∧
    Readable m b l.toNat ∧
    ∀ gwM : GzWitness, gwM.gzBid = gz → GzWriteStepPre prog gEnv m0 os0 mm osm gwM →
      ∃ gw' : GzWitness, gw'.gzBid = gz ∧ FrozenGzWriteStepPost prog gEnv m0 os0 mm osm gwM m os gw' ∧
        GzwwTight prog.tags m gz ∧
        DisjointFrom b (fun x => x ∈ gw'.ownedList ∨ x = os.errnoBlk ∨ os.strerrorBlk = some x)

/-- One iteration of the small-write loop (the remaining obligation of the small branch). -/
def GzwwSmallBodyHyp (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (contracts : ContractEnv)
    (L : Nat → Option LoopAnn) : Prop :=
  ∀ (m : Mem) (os : OSState) (gw : GzWitness) (bufPtr : Val) (len : BitVec 64)
    (m2 : Mem) (os2 : OSState) (gw2 : GzWitness) (roomV : Val),
    GzWriteStepPre prog gEnv m0 os0 m os gw →
    FrozenGzWriteStepPost prog gEnv m0 os0 m os gw m2 os2 gw2 →
    ∀ (k : ContPost), k.onReturn = (fnEntryPost gzwriteTU_fn_gz_write (GzWritePostC prog gEnv m0 os0) m os
      [.ptr gw.gzBid 0, bufPtr, .int .u64 len]).onReturn →
    ∀ b l mm oss, GzwwSmallP prog gEnv m0 os0 gw.gzBid bufPtr len m2 os2 b l mm oss →
    ∀ kk : ContPost, kk.onReturn = k.onReturn →
      (∀ b' l' m' os', gzwwSmallMu prog.tags gw.gzBid l' m' < gzwwSmallMu prog.tags gw.gzBid l mm →
        GzwwSmallP prog gEnv m0 os0 gw.gzBid bufPtr len m2 os2 b' l' m' os' →
        kk.normal { regs := gzwwRegs gw.gzBid b' l' len roomV .undef, stack := [], mem := m', os := os' }) →
      (∀ s, GzwwJoin prog gEnv m0 os0 m os gw len s → kk.onBreak s) →
      vcStmtGen true prog zlibPointerConfig contracts prog.globalEnv (.typedef "z_size_t" (.int .u64)) kk
        { regs := gzwwRegs gw.gzBid b l len roomV .undef, stack := [], mem := mm, os := oss } (gzwwSmallBody L)

theorem gzww_small_of_body {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (hW3 : GzwwW3 prog gEnv)
    {contracts : ContractEnv} {L : Nat → Option LoopAnn}
    (hl0 : L 0 = some (gzwwSmallAnn prog.tags (GzwwSmallP prog gEnv m0 os0)))
    (HB : GzwwSmallBodyHyp prog gEnv m0 os0 contracts L) :
    GzwwBranchHyp true prog gEnv m0 os0 contracts L := by
  intro m os gw bufPtr len m2 os2 gw2 xPos roomV sz hpre hlen hstep F2 hsz hpos hlt hsk hp hx0 hroom k hk hJ
  simp only [↓reduceIte] at hlt ⊢
  refine gzww_small_loop hl0 hJ ?_ (HB m os gw bufPtr len m2 os2 gw2 roomV hstep F2 k hk)
  obtain ⟨⟨gwE, bE, lE, hargs, hsE, hrd, hdis⟩, _⟩ := hpre
  simp only [List.cons.injEq, Val.ptr.injEq, and_true] at hargs
  obtain ⟨hgE, rfl, hlE⟩ := hargs
  cases hlE
  have hgw : gwE = gw := gzww_gw_unique hsE.2.1 hstep.2.1 hgE.symm hsE.2.2.1
  subst hgw
  have hrdm : Readable m bufPtr len.toNat :=
    hrd.resolve_left (fun h0 => hlen (BitVec.eq_of_toNat_eq (by simpa using h0)))
  obtain ⟨hrd2, hdis2⟩ := gzww_buf_frame F2.1 hrdm hdis
  have hrd3 := hrd2
  obtain ⟨bb, off, blk0, hbp, _, hin0, _⟩ := hrd3
  have hoffb : 0 ≤ off.toInt ∧ off.toInt + (len.toNat : Int) < 2 ^ 63 := by
    have := block_size_lt_2_63 blk0
    unfold Mem.inBounds at hin0; simp only [Bool.and_eq_true, decide_eq_true_eq] at hin0; omega
  have hb2 : gw2.gzBid = gwE.gzBid := F2.1.2.2.2.1
  refine ⟨hlen, Nat.le_refl _, ⟨sz, hsz, hlt, hsz⟩, hsk, ⟨xPos, hp, hx0, hroom⟩,
    ⟨bb, off, hbp, hoffb.1, hoffb.2, by rw [hbp]; simp⟩, hrd2, fun gwM hgM hpM => ?_⟩
  have e : gwM = gw2 := gzww_gw_unique hpM.2.1 F2.1.2.2.2.2.2.1 (hgM.trans hb2.symm) hpM.2.2.1
  subst e
  exact ⟨gwM, hgM, gzw_frozenStep_refl hpM, by rw [← hgM]; exact gzww_tight_of_step hW3 hpM, hdis2⟩

end Zlib.Proof.GzwriteWr

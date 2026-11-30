import Zlib.Proof.Gzread.Api.FrozenFT
import Zlib.Proof.Gzread.Load.Spec

/-! # `gz_decomp` with the frozen field type, from the closed coherent spec (`Zlib.Proof.GzreadApiFrozenDC`) -/

namespace Zlib.Proof.GzreadApi
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof Zlib.Proof.GzlibCore Zlib.Proof.GzreadRd
set_option maxRecDepth 200000

theorem gzra_readNat_none {tags : TypeEnv} {m : Mem} {b : BlockId} {off : Int64} {st f : String}
    (hb : m.blocks b = none) : readNatField? tags m (.ptr b off) st f = none := by
  have hr : ∀ o fty, Sem.readVal tags m b o fty = none ∨ ∃ q, Sem.readVal tags m b o fty = some (.ptr b q) := by
    intro o fty
    unfold Sem.readVal
    generalize fty.unqual = ut
    cases ut <;> simp [hb, Mem.readBytes]
  unfold readNatField? readField?
  cases hl : fieldLayout? tags (.structTy st) f with
  | none => simp
  | some p =>
    obtain ⟨foff, fty⟩ := p
    rcases hr (Int64.ofInt (off.toInt + foff)) fty with h | ⟨q, h⟩ <;>
      (simp only [bind, Option.bind]; rw [h])

/-- The pre-state `next_out` block of `gz_decomp` is live (it is writable). -/
theorem gzra_decompPre_out {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m : Mem} {os : OSState} {args : List Val}
    (hp : GzDecompPre prog gEnv m0 os0 m os args) :
    ∃ gw nextOut ob ooff, args = [.ptr gw.gzBid 0] ∧ GzReadStepPre prog gEnv m0 os0 m os gw ∧
      readField? prog.tags m (.ptr gw.gzBid 136) "z_stream_s" "next_out" = some nextOut ∧
      nextOut = .ptr ob ooff ∧ (m.blocks ob).isSome = true := by
  obtain ⟨gw, _, _, nextOut, hargs, hst, _, _, _, hno, _, _, hwr, _⟩ := hp
  obtain ⟨ob, ooff, blk, rfl, hob, _, _⟩ := hwr
  exact ⟨gw, _, ob, ooff, hargs, hst, hno, rfl, by rw [hob]; rfl⟩

theorem gzra_decompFrozen_stack {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m_clean m m' : Mem} {os os' : OSState} {args : List Val} {rv : Val} {bs : List BlockId}
    (hslot : StackSlotExt bs m_clean m) (hp : GzDecompPre prog gEnv m0 os0 m_clean os args)
    (hpo : FrozenGzDecompPost prog gEnv m0 os0 m os args rv m' os') :
    m.nextBlock ≤ m'.nextBlock ∧
    (∀ b ∈ bs, ∀ blk, m.blocks b = some blk → blk.kind = .stack → m'.blocks b = some blk) ∧
    (∀ b blk, m.blocks b = some blk → blk.kind = .stack →
      ∃ blk', m'.blocks b = some blk' ∧ blk'.kind = .stack) := by
  obtain ⟨gwP, noP, ob, ooff, hargsP, hstP, hnoP, rfl, hob⟩ := gzra_decompPre_out hp
  obtain ⟨_, gw2, _, nextOut, hargs2, hno2, F⟩ := hpo
  have hs := F.1.2.2.2.2.2.2.2.2.2.2.2.1
  have e1 : gw2.gzBid = gwP.gzBid := by
    rw [hargsP] at hargs2; simp only [List.cons.injEq, Val.ptr.injEq, and_true] at hargs2; exact hargs2.symm
  obtain ⟨pblk, hpb, _⟩ := hstP.2.1.owned_heap gwP.gzBid (by simp [GzWitness.ownedList])
  have hgz_n : gwP.gzBid ∉ bs := hslot.not_mem_of_isSome (by rw [hpb]; rfl)
  have hno' : readField? prog.tags m (.ptr gwP.gzBid 136) "z_stream_s" "next_out" = some (.ptr ob ooff) := by
    rw [readField?_congr_block prog.tags (hslot.agree _ hgz_n)]; exact hnoP
  rw [e1, hno'] at hno2
  cases hno2
  have hob_n : ob ∉ bs := hslot.not_mem_of_isSome hob
  refine ⟨hs.1, fun x hx blk hbm hk => (hs.2 x blk hbm hk).1 ?_, fun x blk hbm hk => (hs.2 x blk hbm hk).2⟩
  intro hpb'; simp only [PtrBlock, Option.some.injEq] at hpb'; subst hpb'; exact hob_n hx

theorem gzra_decompFrozen_drop {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m_clean m m_after : Mem} {os os' : OSState} {args : List Val} {rv : Val} {bs : List BlockId}
    (hslot : StackSlotExt bs m_clean m)
    (hstk : ∀ x ∈ bs, ∀ b0, m.blocks x = some b0 → b0.kind = .stack → m_after.blocks x = some b0)
    (hp : GzDecompPre prog gEnv m0 os0 m_clean os args)
    (hpo : FrozenGzDecompPost prog gEnv m0 os0 m os args rv m_after os') :
    FrozenGzDecompPost prog gEnv m0 os0 m_clean os args rv (dropBlks m_after bs) os' := by
  obtain ⟨gwP, noP, ob, ooff, hargsP, hstP, hnoP, rfl, hob⟩ := gzra_decompPre_out hp
  have hlib0 := hstP.1
  obtain ⟨pblk, hpb, _⟩ := hstP.2.1.owned_heap gwP.gzBid (by simp [GzWitness.ownedList])
  have hgz_n : gwP.gzBid ∉ bs := hslot.not_mem_of_isSome (by rw [hpb]; rfl)
  have hA : m.blocks gwP.gzBid = m_clean.blocks gwP.gzBid := hslot.agree _ hgz_n
  have hob_n : ob ∉ bs := hslot.not_mem_of_isSome hob
  obtain ⟨⟨gw, r, gw', nextOut, availOut, xHave', availOut', hargs, hrv, hr, hno, hao, hxh, hao', hle, hxeq, hnext,
    hrd, hpres, hpos, hskip, hout, hin, hsize, hprog, hb1, hb2, hcore⟩, gw2, gw2', nextOut2, hargs2, hno2, F⟩ := hpo
  have e1 : gw.gzBid = gwP.gzBid := by
    rw [hargsP] at hargs; simp only [List.cons.injEq, Val.ptr.injEq, and_true] at hargs; exact hargs.symm
  have e2 : gw2.gzBid = gwP.gzBid := by
    rw [hargsP] at hargs2; simp only [List.cons.injEq, Val.ptr.injEq, and_true] at hargs2; exact hargs2.symm
  have hno' : readField? prog.tags m (.ptr gwP.gzBid 136) "z_stream_s" "next_out" = some (.ptr ob ooff) := by
    rw [readField?_congr_block prog.tags hA]; exact hnoP
  have hnoE : nextOut = .ptr ob ooff := by rw [e1, hno'] at hno; cases hno; rfl
  subst hnoE
  obtain ⟨gblk, hgb, hgk, _⟩ := hcore.2.2.2.2.1.owned_heap gw'.gzBid (by simp [GzWitness.ownedList])
  have hgz'_n : gw'.gzBid ∉ bs := (hslot.drop_blocks_eq_of_nonStack hstk hgb (by rw [hgk]; decide)).1
  have hD := dropBlks_blocks_not_mem m_after bs hgz'_n
  have hAg : m.blocks gw.gzBid = m_clean.blocks gw.gzBid := by rw [e1]; exact hA
  have hAg2 : m.blocks gw2.gzBid = m_clean.blocks gw2.gzBid := by rw [e2]; exact hA
  have hDo := dropBlks_blocks_not_mem m_after bs hob_n
  refine ⟨⟨gw, r, gw', .ptr ob ooff, availOut, xHave', availOut', hargs, hrv, hr, ?_, ?_, ?_, ?_, hle, hxeq, ?_,
    ?_, ?_, ?_, ?_, hout, hin, ?_, ?_, hb1, hb2, hcore.drop hslot hstk hlib0⟩, gw2, gw2', nextOut2, hargs2, ?_,
    F.drop hslot hstk hlib0⟩
  · rw [← readField?_congr_block prog.tags hAg]; exact hno
  · rw [← readNatField?_congr_block prog.tags hAg]; exact hao
  · rw [readNatField?_congr_block prog.tags hD]; exact hxh
  · rw [readNatField?_congr_block prog.tags hD]; exact hao'
  · rw [readField?_congr_block prog.tags hD]; exact hnext
  · exact hrd.imp id (Readable.congr_block hDo)
  · intro ob' ooff' he
    cases he
    exact PreservesOutsideRange.congr_block (hslot.agree ob hob_n).symm hDo (hpres ob ooff rfl)
  · rw [readIntField?_congr_block prog.tags hD, hpos, readIntField?_congr_block prog.tags hAg]
  · rw [readIntField?_congr_block prog.tags hD, hskip, readIntField?_congr_block prog.tags hAg]
  · rw [readNatField?_congr_block prog.tags hD, hsize, readNatField?_congr_block prog.tags hAg]
  · intro hr0 hx0
    rcases hprog hr0 hx0 with ⟨⟨eof, he, hne⟩, hai⟩ | ⟨hhow, hbud⟩
    · exact Or.inl ⟨⟨eof, by rw [readIntField?_congr_block prog.tags hD]; exact he, hne⟩,
        by rw [readNatField?_congr_block prog.tags hD]; exact hai⟩
    · refine Or.inr ⟨by rw [readIntField?_congr_block prog.tags hD]; exact hhow, fun rb hrb => ?_⟩
      obtain ⟨rb', h1, h2⟩ := hbud rb hrb
      refine ⟨rb', h1, h2.imp id (fun ⟨e, hh⟩ => ⟨e, fun a0 a' ha0 ha' => ?_⟩)⟩
      have hh' := hh a0 a' (by rw [readNatField?_congr_block prog.tags hAg]; exact ha0)
        (by rw [readNatField?_congr_block prog.tags hD] at ha'; exact ha')
      refine ⟨hh'.1, fun ⟨iw, hiw, hmode, hbits⟩ => hh'.2 ⟨iw, hiw, ?_, ?_⟩⟩
      · by_cases hib : iw.stBid ∈ bs
        · rw [gzra_readNat_none (hslot.abs_clean _ hib)] at hmode; cases hmode
        · rw [readNatField?_congr_block prog.tags (hslot.agree _ hib)]; exact hmode
      · by_cases hib : iw.stBid ∈ bs
        · rw [gzra_readNat_none (hslot.abs_clean _ hib)] at hbits; cases hbits
        · rw [readNatField?_congr_block prog.tags (hslot.agree _ hib)]; exact hbits
  · rw [← readField?_congr_block prog.tags hAg2]; exact hno2

/-- `gz_decomp` with the frozen field type of `FrozenGzreadSpecs`, from a coherent spec. -/
noncomputable def gzraDecompSpecFrozen {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {userExt : ExtHandler}
    (S : FrozenCallSafeSpec prog zlibPointerConfig (zlibExt userExt) gzreadTU_fn_gz_decomp
      (GzDecompPre prog gEnv m0 os0) (Zlib.Proof.Gzread.FrozenGzDecompPostCoh prog gEnv m0 os0)) :
    FrozenCallSafeSpec prog zlibPointerConfig (zlibExt userExt) gzreadTU_fn_gz_decomp
      (GzDecompPre prog gEnv m0 os0) (FrozenGzDecompPost prog gEnv m0 os0) :=
  gzrdWeakenPostPre S (fun _ _ _ _ _ _ hp hq => Zlib.Proof.Gzread.frozenGzDecompPost_of_coh hp hq)
    (fun hslot hp hpo => gzra_decompFrozen_stack hslot hp hpo)
    (fun hslot hp hpo => gzra_decompFrozen_drop hslot (gzra_decompFrozen_stack hslot hp hpo).2.1 hp hpo)

end Zlib.Proof.GzreadApi

import Zlib.Proof.Gzread.Api.CloseR

/-! # `gzclose_r`: the frame obligations of `gzraCloseRSpec` and `gzclose_r_safe` from the spec
(`Zlib.Proof.GzreadPubCloseR1`) -/

namespace Zlib.Proof.GzreadPub
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof Zlib.Proof.GzlibCore
set_option maxRecDepth 200000

theorem gzrp_readVal_ptr_ne_some_blk {tags : TypeEnv} {m : Mem} {b pb : BlockId}
    {off poff : Int64} {ty : CTy} (hne : b ≠ pb)
    (h : Sem.readVal tags m b off ty = some (.ptr pb poff)) :
    ∃ blk, m.blocks b = some blk := by
  by_cases hnone : m.blocks b = none
  · exfalso
    unfold Sem.readVal at h
    dsimp only [bind, Option.bind, pure, Pure.pure] at h
    match hty : ty.unqual with
    | .void | .structTy _ | .unionTy _ | .anonStruct _ | .anonUnion _ | .const_ _ | .typedef _ _ =>
      rw [hty] at h; cases h
    | .array _ _ =>
      rw [hty] at h
      dsimp only at h
      cases h
      exact hne rfl
    | .int k =>
      rw [hty] at h
      dsimp only [CTy.intKind?] at h
      rw [hnone] at h
      cases h
    | .enumTy _ _ =>
      rw [hty] at h
      dsimp only [CTy.intKind?] at h
      rw [hnone] at h
      cases h
    | .ptr _ =>
      rw [hty] at h
      dsimp only at h
      rw [hnone] at h
      cases h
    | .fnPtr _ _ _ =>
      rw [hty] at h
      dsimp only at h
      rw [hnone] at h
      cases h
    | .vaList =>
      rw [hty] at h
      dsimp only [Mem.readBytes] at h
      rw [hnone] at h
      cases h
  · cases hb : m.blocks b with
    | none => contradiction
    | some blk => exact ⟨blk, rfl⟩

theorem gzrp_readField?_ptr_ne_some_blk {tags : TypeEnv} {m : Mem} {b pb : BlockId}
    {off poff : Int64} {st fld : String} (hne : b ≠ pb)
    (h : readField? tags m (.ptr b off) st fld = some (.ptr pb poff)) :
    ∃ blk, m.blocks b = some blk := by
  unfold readField? at h
  dsimp only [bind, Option.bind] at h
  cases hfl : fieldLayout? tags (.structTy st) fld with
  | none => rw [hfl] at h; cases h
  | some p =>
    rw [hfl] at h
    dsimp only at h
    exact gzrp_readVal_ptr_ne_some_blk hne h


/-- `ZlibInv` under a caller stack-slot extension. -/
theorem gzrp_zlibInv_slot {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {v : ClientView} {owned : BlockSet} {m m' : Mem} {os : OSState} {bs : List BlockId}
    (hinv : ZlibInv prog gEnv m0 os0 v owned m os)
    (hro : StackSlotExt bs m m') :
    ZlibInv prog gEnv m0 os0 v owned m' os := by
  rcases hinv with ⟨hbase, hall, hnon, hze0, streamWits, gzWits,
    hms, hmg, hnd_v, hnd_all, hown, hst, hgz, hstr, hsafe, hrest, hapart⟩
  have hbase' : BaseInv m0 os0 v owned m' os := by
    refine ⟨?_, hbase.errnoBlkEq, ?_, ?_, hbase.emptyNoOwned⟩
    · intro b hm0 hne
      have hm := hbase.roGlobals b hm0 hne
      have hmIsSome : (m.blocks b).isSome = true := by rw [hm]; exact hm0
      rw [hro.agree b (hro.not_mem_of_isSome hmIsSome), hm]
    · rcases hbase.errnoValid with ⟨blk, hblk, hsz, hal, hperm, hkind⟩
      exact ⟨blk, by rw [hro.agree _ (hro.not_mem_of_some hblk)]; exact hblk, hsz, hal, hperm, hkind⟩
    · intro b hown'
      rw [hro.agree b (hro.not_mem_of_isSome (hbase.ownedActive b hown'))]
      exact hbase.ownedActive b hown'
  refine ⟨hbase', hall, hnon, hze0, streamWits, gzWits,
    hms, hmg, hnd_v, hnd_all, hown, ?_, ?_, ?_, fun gb hgb => ?_, fun gb hgb => ?_,
    ⟨hapart.1, hapart.2.congr (let ⟨_, hb, _⟩ := hapart.2; hro.agree _ (hro.not_mem_of_some hb))⟩⟩
  rotate_left 3
  · obtain ⟨gw, hg, rfl⟩ := List.mem_map.mp (show gb ∈ gzWits.map GzWitness.gzBid by rw [hmg]; exact hgb)
    obtain ⟨blk, hblk, _⟩ := (hgz gw hg).owned_heap gw.gzBid (by simp [GzWitness.ownedList])
    exact (hsafe gw.gzBid hgb).congr_block (hro.agree _ (hro.not_mem_of_some hblk)) rfl
  · obtain ⟨gw, hg, rfl⟩ := List.mem_map.mp (show gb ∈ gzWits.map GzWitness.gzBid by rw [hmg]; exact hgb)
    obtain ⟨blk, hblk, _⟩ := (hgz gw hg).owned_heap gw.gzBid (by simp [GzWitness.ownedList])
    exact (hrest gw.gzBid hgb).congr_block (hro.agree _ (hro.not_mem_of_some hblk))
  · intro p hp
    rcases hst p hp with ⟨hss, hnotown, hnotwin⟩
    refine ⟨?_, hnotown, hnotwin⟩
    have hst_mem : p.2.stBid ∈ p.2.ownedList := p.2.stBid_mem_ownedList
    have hown_st : owned p.2.stBid := (hown _).mpr (mem_allOwnedList_of_stream hp hst_mem)
    have hne : p.1 ≠ p.2.stBid := fun heq => hnotown (heq ▸ hown_st)
    have hsb_blk : (m.blocks p.1).isSome = true := by
      rcases gzrp_readField?_ptr_ne_some_blk hne hss.state_eq with ⟨blk, hblk⟩
      simp [hblk]
    rcases p with ⟨sb, sw⟩
    cases sw with
    | deflate dw =>
      refine ⟨hro.deflateStateInv hsb_blk hss.1, ?_⟩
      rcases Option.isSome_iff_exists.mp hsb_blk with ⟨sblk, hsblk'⟩
      obtain ⟨dt, hdt⟩ := hss.2.1
      obtain ⟨stblk, hstblk, _⟩ := DeflateStateInv.owned_heap hss.1 dw.stBid
        (by simp [DeflateWitness.ownedList])
      exact ⟨⟨dt, by rw [readIntField?_congr_block prog.tags (hro.agree sb (hro.not_mem_of_some hsblk'))]; exact hdt⟩,
        hss.2.2.congr_block (hro.agree _ (hro.not_mem_of_some hstblk))⟩
    | inflate iw => exact hro.inflateStateInv hsb_blk hss
    | inflateBack ibw => exact hro.inflateBackInv hsb_blk hss
  · intro gw hg
    exact hro.gzStateInv (hgz gw hg)
  · intro b hb
    obtain ⟨hno, hm0b, hne, blk, hblk, hgk, hgp⟩ := hstr b hb
    refine ⟨hno, hm0b, hne, blk, ?_, hgk, hgp⟩
    rw [hro.agree b (hro.not_mem_of_some hblk)]
    exact hblk

end Zlib.Proof.GzreadPub

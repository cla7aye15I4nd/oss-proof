import Zlib.Proof.Deflate.Api.Copy.Copy18

/-!
# `deflateCopy`: the copy's strict head clause (`Zlib.Proof.DeflateApiCopy19`), proving `DCopyFinalHead`

The copy's `head` agrees with the source's on all `hash_size` entries and its `prev` on the copied
`slid || strstart - insert > w_size ? w_size : strstart - insert` entries, so the source's clause transports
(`slidOnceValid_transport`, `dapi_cover`).
-/

namespace Zlib.Proof.DeflateApi

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate Zlib.Proof

set_option maxRecDepth 200000
set_option maxHeartbeats 800000

theorem dapi_cover {wsize S I c : Nat} (hw : 0 < wsize) (hc : c = wsize ∨ (S - I ≤ wsize ∧ c = S - I)) :
    ∀ p, 0 < p → p + I < S → p % wsize < c := by
  intro p _ hp
  rcases hc with rfl | ⟨hle, rfl⟩
  · exact Nat.mod_lt _ hw
  · rw [Nat.mod_eq_of_lt (by omega)]; omega

theorem dapi_u16_copy {tags : TypeEnv} {m1 m2 : Mem} {b1 b2 : BlockId} {blk1 blk2 : Block} {n i : Nat}
    (hb1 : m1.blocks b1 = some blk1) (hb2 : m2.blocks b2 = some blk2)
    (hba1 : blk1.baseAddr.toNat % 2 = 0) (hba2 : blk2.baseAddr.toNat % 2 = 0)
    (hs1 : 2 * n ≤ blk1.size) (hs2 : 2 * n ≤ blk2.size)
    (hby : ∀ j < 2 * n, blk2.bytes j = blk1.bytes j) (hi : i < n) :
    Sem.readVal tags m2 b2 (Int64.ofNat (2 * i)) (.int .u16) = Sem.readVal tags m1 b1 (Int64.ofNat (2 * i)) (.int .u16) := by
  have hl1 := blk1.sizeLt
  rw [ptrDiffLimit_val] at hl1
  have ht : (Int64.ofNat (2 * i)).toInt = ((2 * i : Nat) : Int) := int64_ofNat_toInt_dw (by omega)
  have hal : ∀ blk : Block, blk.baseAddr.toNat % 2 = 0 → Mem.isAligned blk (Int64.ofNat (2 * i)) 2 = true := by
    intro blk hb
    unfold Mem.isAligned; rw [ht]
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, Int.toNat_natCast]
    refine ⟨⟨by omega, by decide⟩, by omega⟩
  refine dapi_readVal_int_cross hb1 hb2 (by rw [show IntKind.u16.align = 2 from rfl, hal _ hba1, hal _ hba2])
    (inBounds_iff.mpr ⟨by rw [ht]; omega, by rw [ht]; show _ + 2 ≤ _; simp; omega⟩)
    (inBounds_iff.mpr ⟨by rw [ht]; omega, by rw [ht]; show _ + 2 ≤ _; simp; omega⟩) ?_
  intro t ht2
  rw [ht]; simp only [Int.toNat_natCast]
  exact hby _ (by have : t < 2 := ht2; omega)

theorem dapi_bwa_copy {blk blk' src : Block} {bs : List MemByte} {n : Nat}
    (hw : BlockWrittenAt blk blk' 0 bs)
    (hbs : bs = (List.range n).map (fun i => src.bytes ((0 : Int64).toInt.toNat + i))) :
    ∀ j < n, blk'.bytes j = src.bytes j := by
  intro j hj
  rw [hw.2 j, hbs]
  have h0 : (0 : Int64).toInt.toNat = 0 := rfl
  simp only [h0, Nat.zero_add, List.length_map, List.length_range, Nat.sub_zero]
  split
  · simp [List.getElem?_range hj]
  · rename_i hh; exact absurd ⟨Nat.zero_le _, hj⟩ hh

theorem dapi_readBytes_eq {m : Mem} {b : BlockId} {blk : Block} {n : Nat} {bs : List MemByte}
    (hb : m.blocks b = some blk) (h : m.readBytes b 0 n = some bs) :
    bs = (List.range n).map (fun i => blk.bytes ((0 : Int64).toInt.toNat + i)) := by
  unfold Mem.readBytes at h; rw [hb] at h
  by_cases hin : Mem.inBounds blk 0 n = true
  · simp [hin] at h; rw [show (0 : Int64).toInt.toNat = 0 from rfl]; simpa using h.symm
  · simp [hin] at h
    rw [show (guard False : Option Unit) = none from rfl] at h; cases h

set_option maxHeartbeats 40000000 in
theorem dCopyFinalHead_holds {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) : DCopyFinalHead h userExt := by
  intro mc os db doff sb soff dw cBid cblk mcp wsize hsize lit rvW rvP rvH rvB a1 m1 a2 m2 a3 m3 a4 m4 m5 m6 m7 m8 m9
    m10 m11 m12 m13 m14 m15 m16 m17 bW bP bH bB cnt pOutOff hlib htc_d hm0_db hdb_ne_err htc_s hdw hdt_s hsb_not hfresh
    hdb_ne_sb hdb_not_own hc_none hc_ge hnb hoth hcb hck hcp hcsz hcal hcba hcby r_ws r_hs r_lb hca1 hmut1 hca2 hmut2
    hca3 hmut3 hca4 hmut4 hsB hW hP hH hB hnext5 hoth5 hdbytes hmut6 hsD6 hmut7 hsB7 hbW hnext8 hoth8 hwcopy hbP hnext9
    hoth9 hcntf hpcopy hbH hnext10 hoth10 hhcopy hbB hpout hmut11 hsB11 hnext12 hoth12 hbcopy hmut13 hsB13 hnext14
    hoth14 hscopy hbm15 hld15 hbm16 hld16 hbm17 hld17
  have hfe := dCopyFieldEq_holds h userExt mc os db doff sb soff dw cBid cblk mcp wsize hsize lit rvW rvP rvH rvB a1 m1 a2 m2 a3 m3 a4 m4 m5 m6 m7 m8 m9
    m10 m11 m12 m13 m14 m15 m16 m17 bW bP bH bB cnt pOutOff hlib htc_d hm0_db hdb_ne_err htc_s hdw hdt_s hsb_not hfresh
    hdb_ne_sb hdb_not_own hc_none hc_ge hnb hoth hcb hck hcp hcsz hcal hcba hcby r_ws r_hs r_lb hca1 hmut1 hca2 hmut2
    hca3 hmut3 hca4 hmut4 hsB hW hP hH hB hnext5 hoth5 hdbytes hmut6 hsD6 hmut7 hsB7 hbW hnext8 hoth8 hwcopy hbP hnext9
    hoth9 hcntf hpcopy hbH hnext10 hoth10 hhcopy hbB hpout hmut11 hsB11 hnext12 hoth12 hbcopy hmut13 hsB13 hnext14
    hoth14 hscopy hbm15 hld15 hbm16 hld16 hbm17 hld17
  subst hbW hbP hbH hbB
  have hsrc := hdw.2.2.1
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, ⟨wbits, wsz, wmask, winSize, _, hws', _, _, _, _, hwpow, _,
    _, _, _, hprvp, hprvblk, hprval, _, ⟨insH, hbits, hsz', hmask, hshift, hblk, _, _, hhs, _, _, _, _, hhpow, _, _,
    _, _, hhp, hhblk, _, _, hhsize2, _, hhba, _⟩, _⟩, _⟩ := hdw.1
  rw [r_ws] at hws'; injection hws' with e; subst e
  rw [r_hs] at hhs; injection hhs with e; subst e
  have hw0 : 0 < wsize := by rw [hwpow]; exact Nat.pow_pos (by decide)
  -- fresh block facts
  have hl4 : DCLive mc m4 cBid [.ptr bB 0, .ptr bH 0, .ptr bP 0, .ptr bW 0] :=
    ((((DCLive.init hc_none hoth hcb hck).alloc hca1 hmut1).alloc hca2 hmut2).alloc hca3 hmut3).alloc hca4 hmut4
  have hlv := hl4.2.2.2.1
  obtain ⟨_, hBn, hBc⟩ := hlv _ (.head _) bB rfl
  obtain ⟨_, hHn, hHc⟩ := hlv _ (.tail _ (.head _)) bH rfl
  obtain ⟨_, hPn, hPc⟩ := hlv _ (.tail _ (.tail _ (.head _))) bP rfl
  obtain ⟨_, hWn, hWc⟩ := hlv _ (.tail _ (.tail _ (.tail _ (.head _)))) bW rfl
  have hpw := hl4.2.2.2.2
  have hBH : bB ≠ bH := fun e => (List.pairwise_cons.mp hpw).1 _ (.head _) bB rfl (by rw [e])
  have hBP : bB ≠ bP := fun e => (List.pairwise_cons.mp hpw).1 _ (.tail _ (.head _)) bB rfl (by rw [e])
  have hpw2 := (List.pairwise_cons.mp hpw).2
  have hHP : bH ≠ bP := fun e => (List.pairwise_cons.mp hpw2).1 _ (.head _) bH rfl (by rw [e])
  have hHW : bH ≠ bW := fun e => (List.pairwise_cons.mp hpw2).1 _ (.tail _ (.head _)) bH rfl (by rw [e])
  have hPW : bP ≠ bW := fun e =>
    (List.pairwise_cons.mp (List.pairwise_cons.mp hpw2).2).1 _ (.head _) bP rfl (by rw [e])
  obtain ⟨_, _, dblk0, hdp, hdb0, _⟩ := id htc_d
  cases hdp
  have hne_db : ∀ x, mc.blocks x = none → x ≠ db := fun x hx e => by rw [e, hdb0] at hx; cases hx
  -- source blocks unchanged up to m9
  have hhd_c : dw.headBid ≠ cBid := fun e => by rw [e, hc_none] at hhblk; cases hhblk
  have hhd_d : dw.headBid ≠ db := fun e => hdb_not_own (by rw [← e]; simp [DeflateWitness.ownedList])
  have hmcx : ∀ x blk, mc.blocks x = some blk → x ≠ bH ∧ x ≠ bP ∧ x ≠ bW ∧ x ≠ bB := fun x blk hx =>
    ⟨(fun e => by rw [e, hHn] at hx; cases hx), (fun e => by rw [e, hPn] at hx; cases hx),
     (fun e => by rw [e, hWn] at hx; cases hx), (fun e => by rw [e, hBn] at hx; cases hx)⟩
  have hkeep4 : ∀ x blk, mc.blocks x = some blk → m4.blocks x = some blk := fun x blk hx => by
    have hxc : x ≠ cBid := fun e => by subst e; rw [hc_none] at hx; cases hx
    rw [hl4.2.2.1 x hxc (fun v hv hvx => by
      obtain ⟨_, hn, _⟩ := hlv v hv x hvx; rw [hx] at hn; cases hn)]; exact hx
  have hkeep8 : ∀ x blk, mc.blocks x = some blk → x ≠ db → x ≠ cBid → m8.blocks x = some blk := fun x blk hx hd hc => by
    obtain ⟨_, _, h3, _⟩ := hmcx x blk hx
    rw [hoth8 x h3, hmut7.2.1 x hc, hmut6.2.1 x hd, hoth5 x hd]; exact hkeep4 x blk hx
  have hhd9 : m9.blocks dw.headBid = some hblk := by
    obtain ⟨_, h2, _, _⟩ := hmcx _ _ hhblk
    rw [hoth9 _ h2]; exact hkeep8 _ _ hhblk hhd_d hhd_c
  obtain ⟨pblk0, hpb0, _, _, hpsz, _⟩ := hprvblk
  have hpv_c : dw.prevBid ≠ cBid := fun e => by rw [e, hc_none] at hpb0; cases hpb0
  have hpv_d : dw.prevBid ≠ db := fun e => hdb_not_own (by rw [← e]; simp [DeflateWitness.ownedList])
  have hpv8 := hkeep8 _ _ hpb0 hpv_d hpv_c
  -- the copied `head`
  obtain ⟨blkH, blkH10, bytesH, hbH9, hrdH, hbH10, hwH⟩ := hhcopy
  have hbsH := dapi_readBytes_eq hhd9 hrdH
  have hcpH := dapi_bwa_copy hwH hbsH
  have hbH17 : m17.blocks bH = some blkH10 := by
    rw [hbm17.otherEq bH hHc, hbm16.otherEq bH hHc, hbm15.otherEq bH hHc, hoth14 bH (Ne.symm hBH),
      hmut13.2.1 bH hHc, hoth12 bH (Ne.symm hBH), hmut11.2.1 bH hHc]; exact hbH10
  obtain ⟨bid3, blkH0, he3, _, _, _, hbH_a3, _, _, hbH_sz, _, hbH_ba, _⟩ : ∃ bid blk, Val.ptr bH 0 = .ptr bid 0 ∧
      m2.blocks bid = none ∧ m2.nextBlock ≤ bid ∧ a3.nextBlock = bid + 1 ∧ a3.blocks bid = some blk ∧
      blk.kind = .heap ∧ blk.perm = .rw ∧ blk.size = ((BitVec.ofNat 32 hsize).toNat * (BitVec.ofNat 32 2).toNat) % 2 ^ 32 ∧
      blk.align = 16 ∧ blk.baseAddr.toNat % 16 = 0 ∧ True := by
    rcases hca3 with ⟨hbad, _⟩ | ⟨bid, blk, he, h1, h2, h3, h4, h5, h6, h7, h8, h9, _⟩
    · cases hbad
    · exact ⟨bid, blk, he, h1, h2, h3, h4, h5, h6, h7, h8, h9, trivial⟩
  injection he3 with e1; subst e1
  have hbH9' : m9.blocks bH = some blkH0 := by
    rw [hoth9 bH hHP, hoth8 bH hHW, hmut7.2.1 bH hHc, hmut6.2.1 bH (hne_db _ hHn), hoth5 bH (hne_db _ hHn),
      hmut4.2.1 bH hHc]
    refine zc_keep hca4 ?_
    rw [hmut3.2.1 bH hHc]; exact hbH_a3
  rw [hbH9'] at hbH9; injection hbH9 with e; subst e
  have hhs_le : hsize ≤ 65536 := by
    rw [hhpow]; exact Nat.le_trans (Nat.pow_le_pow_right (by decide) (by assumption)) (by decide)
  have hhead_eq : ∀ i < hsize, Sem.readVal prog.tags m17 bH (Int64.ofNat (2 * i)) (.int .u16) =
      Sem.readVal prog.tags mc dw.headBid (Int64.ofNat (2 * i)) (.int .u16) := fun i hi =>
    dapi_u16_copy hhblk hbH17 hhba (by rw [hwH.1.2.2.2.2]; omega) hhsize2
      (by rw [hwH.1.1, hbH_sz]; simp only [BitVec.toNat_ofNat]; omega) hcpH hi
  -- the copied `prev`
  obtain ⟨blkP, blkP9, bytesP, hbP8, hrdP, hbP9, hwP⟩ := hpcopy
  have hbsP := dapi_readBytes_eq hpv8 hrdP
  have hcpP := dapi_bwa_copy hwP hbsP
  have hbP17 : m17.blocks bP = some blkP9 := by
    rw [hbm17.otherEq bP hPc, hbm16.otherEq bP hPc, hbm15.otherEq bP hPc, hoth14 bP (Ne.symm hBP),
      hmut13.2.1 bP hPc, hoth12 bP (Ne.symm hBP), hmut11.2.1 bP hPc, hoth10 bP (Ne.symm hHP)]; exact hbP9
  obtain ⟨bid2, blkP0, he2, _, _, _, hbP_a2, _, _, hbP_sz, _, hbP_ba, _⟩ : ∃ bid blk, Val.ptr bP 0 = .ptr bid 0 ∧
      m1.blocks bid = none ∧ m1.nextBlock ≤ bid ∧ a2.nextBlock = bid + 1 ∧ a2.blocks bid = some blk ∧
      blk.kind = .heap ∧ blk.perm = .rw ∧ blk.size = ((BitVec.ofNat 32 wsize).toNat * (BitVec.ofNat 32 2).toNat) % 2 ^ 32 ∧
      blk.align = 16 ∧ blk.baseAddr.toNat % 16 = 0 ∧ True := by
    rcases hca2 with ⟨hbad, _⟩ | ⟨bid, blk, he, h1, h2, h3, h4, h5, h6, h7, h8, h9, _⟩
    · cases hbad
    · exact ⟨bid, blk, he, h1, h2, h3, h4, h5, h6, h7, h8, h9, trivial⟩
  injection he2 with e1; subst e1
  have hbP8' : m8.blocks bP = some blkP0 := by
    rw [hoth8 bP hPW, hmut7.2.1 bP hPc, hmut6.2.1 bP (hne_db _ hPn), hoth5 bP (hne_db _ hPn), hmut4.2.1 bP hPc]
    refine zc_keep hca4 ?_
    rw [hmut3.2.1 bP hPc]; refine zc_keep hca3 ?_
    rw [hmut2.2.1 bP hPc]; exact hbP_a2
  rw [hbP8'] at hbP8; injection hbP8 with e; subst e
  obtain ⟨ss0, ins0, hss0, hins0, hcnt⟩ := hcntf
  have hws_le : wsize ≤ 32768 := by
    rw [hwpow]; exact Nat.le_trans (Nat.pow_le_pow_right (by decide) (by assumption)) (by decide)
  have hcnt_le : cnt ≤ wsize := by omega
  have hprev_eq : ∀ j < cnt, Sem.readVal prog.tags m17 bP (Int64.ofNat (2 * j)) (.int .u16) =
      Sem.readVal prog.tags mc dw.prevBid (Int64.ofNat (2 * j)) (.int .u16) := fun j hj =>
    dapi_u16_copy hpb0 hbP17 (hprval _ hpb0) (by rw [hwP.1.2.2.2.2]; omega)
      (by omega)
      (by rw [hwP.1.1, hbP_sz]; simp only [BitVec.toNat_ofNat]; omega) hcpP hj
  -- the clause
  refine ⟨?_, ?_⟩
  · intro level matches_ hs ws ss ins h1 h2 h3 h4 h5 h6
    have r1 := (show readIntField? prog.tags m17 (.ptr cBid 0) "internal_state" "level" =
      readIntField? prog.tags mc (.ptr dw.stBid 0) "internal_state" "level" by
        unfold readIntField?; rw [hfe "level" 196 4 rfl rfl rfl (fun e n h => by cases h)
          (by intro i a b; simp only [dapiCopyMod]; omega)])
    have r2 := (show readNatField? prog.tags m17 (.ptr cBid 0) "internal_state" "matches" =
      readNatField? prog.tags mc (.ptr dw.stBid 0) "internal_state" "matches" by
        unfold readNatField?; rw [hfe "matches" 5928 4 rfl rfl rfl (fun e n h => by cases h)
          (by intro i a b; simp only [dapiCopyMod]; omega)])
    have r3 := (show readNatField? prog.tags m17 (.ptr cBid 0) "internal_state" "hash_size" =
      readNatField? prog.tags mc (.ptr dw.stBid 0) "internal_state" "hash_size" by
        unfold readNatField?; rw [hfe "hash_size" 132 4 rfl rfl rfl (fun e n h => by cases h)
          (by intro i a b; simp only [dapiCopyMod]; omega)])
    have r4 := (show readNatField? prog.tags m17 (.ptr cBid 0) "internal_state" "w_size" =
      readNatField? prog.tags mc (.ptr dw.stBid 0) "internal_state" "w_size" by
        unfold readNatField?; rw [hfe "w_size" 80 4 rfl rfl rfl (fun e n h => by cases h)
          (by intro i a b; simp only [dapiCopyMod]; omega)])
    have r5 := (show readNatField? prog.tags m17 (.ptr cBid 0) "internal_state" "strstart" =
      readNatField? prog.tags mc (.ptr dw.stBid 0) "internal_state" "strstart" by
        unfold readNatField?; rw [hfe "strstart" 172 4 rfl rfl rfl (fun e n h => by cases h)
          (by intro i a b; simp only [dapiCopyMod]; omega)])
    have r6 := (show readNatField? prog.tags m17 (.ptr cBid 0) "internal_state" "insert" =
      readNatField? prog.tags mc (.ptr dw.stBid 0) "internal_state" "insert" by
        unfold readNatField?; rw [hfe "insert" 5932 4 rfl rfl rfl (fun e n h => by cases h)
          (by intro i a b; simp only [dapiCopyMod]; omega)])
    have h1' := r1 ▸ h1
    have h2' := r2 ▸ h2
    have h3' := r3 ▸ h3
    have h4' := r4 ▸ h4
    have h5' := r5 ▸ h5
    have h6' := r6 ▸ h6
    rw [r_hs] at h3'; injection h3' with e; subst e
    rw [r_ws] at h4'; injection h4' with e; subst e
    rw [hss0] at h5'; injection h5' with e; subst e
    rw [hins0] at h6'; injection h6' with e; subst e
    obtain ⟨hA, hB⟩ := hsrc.1 level matches_ hsize wsize ss0 ins0 h1' h2' r_hs r_ws hss0 hins0
    refine ⟨fun hl i hi => ?_, fun hl => ?_⟩
    · obtain ⟨hv, hrd, hb⟩ := hA hl i hi
      exact ⟨hv, (hhead_eq i hi).trans hrd, hb⟩
    · exact slidOnceValid_transport hhead_eq hprev_eq (dapi_cover hw0 hcnt) (hB hl)

  · intro level matches_ hs ws ss lk h1 h2 h3 h4 h5 h6
    have r1 := (show readIntField? prog.tags m17 (.ptr cBid 0) "internal_state" "level" =
      readIntField? prog.tags mc (.ptr dw.stBid 0) "internal_state" "level" by
        unfold readIntField?; rw [hfe "level" 196 4 rfl rfl rfl (fun e n h => by cases h)
          (by intro i a b; simp only [dapiCopyMod]; omega)])
    have r2 := (show readNatField? prog.tags m17 (.ptr cBid 0) "internal_state" "matches" =
      readNatField? prog.tags mc (.ptr dw.stBid 0) "internal_state" "matches" by
        unfold readNatField?; rw [hfe "matches" 5928 4 rfl rfl rfl (fun e n h => by cases h)
          (by intro i a b; simp only [dapiCopyMod]; omega)])
    have r3 := (show readNatField? prog.tags m17 (.ptr cBid 0) "internal_state" "hash_size" =
      readNatField? prog.tags mc (.ptr dw.stBid 0) "internal_state" "hash_size" by
        unfold readNatField?; rw [hfe "hash_size" 132 4 rfl rfl rfl (fun e n h => by cases h)
          (by intro i a b; simp only [dapiCopyMod]; omega)])
    have r4 := (show readNatField? prog.tags m17 (.ptr cBid 0) "internal_state" "w_size" =
      readNatField? prog.tags mc (.ptr dw.stBid 0) "internal_state" "w_size" by
        unfold readNatField?; rw [hfe "w_size" 80 4 rfl rfl rfl (fun e n h => by cases h)
          (by intro i a b; simp only [dapiCopyMod]; omega)])
    have r5 := (show readNatField? prog.tags m17 (.ptr cBid 0) "internal_state" "strstart" =
      readNatField? prog.tags mc (.ptr dw.stBid 0) "internal_state" "strstart" by
        unfold readNatField?; rw [hfe "strstart" 172 4 rfl rfl rfl (fun e n h => by cases h)
          (by intro i a b; simp only [dapiCopyMod]; omega)])
    have r6 := (show readNatField? prog.tags m17 (.ptr cBid 0) "internal_state" "lookahead" =
      readNatField? prog.tags mc (.ptr dw.stBid 0) "internal_state" "lookahead" by
        unfold readNatField?; rw [hfe "lookahead" 180 4 rfl rfl rfl (fun e n h => by cases h)
          (by intro i a b; simp only [dapiCopyMod]; omega)])
    have h1' := r1 ▸ h1
    have h2' := r2 ▸ h2
    have h3' := r3 ▸ h3
    have h4' := r4 ▸ h4
    have h5' := r5 ▸ h5
    have h6' := r6 ▸ h6
    rw [r_hs] at h3'; injection h3' with e; subst e
    rw [r_ws] at h4'; injection h4' with e; subst e
    obtain ⟨hA, hB⟩ := hsrc.2 level matches_ hsize wsize ss lk h1' h2' r_hs r_ws h5' h6'
    refine ⟨fun hl i hi => ?_, fun hl i hi => ?_⟩
    · obtain ⟨hv, hrd, hb⟩ := hA hl i hi
      exact ⟨hv, (hhead_eq i hi).trans hrd, hb⟩
    · obtain ⟨hv, hrd, hb⟩ := hB hl i hi
      exact ⟨hv, (hhead_eq i hi).trans hrd, hb⟩

end Zlib.Proof.DeflateApi

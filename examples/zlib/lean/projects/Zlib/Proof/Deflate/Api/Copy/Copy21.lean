import Zlib.Proof.Deflate.Api.Copy.Copy20

/-!
# `deflateCopy`: the hash-chain and heap groups of the copy's core (`Zlib.Proof.DeflateApiCopy21`)
-/

namespace Zlib.Proof.DeflateApi

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate Zlib.Proof

set_option maxRecDepth 200000
set_option maxHeartbeats 800000

set_option maxHeartbeats 40000000 in
theorem dCopyCoreChain_holds {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) : DCopyCoreChain h userExt := by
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
  have hsrc := hdw.2.2.1.1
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
  intro level matches_ ws hs ss ins h1 h2 h3 h4 h5 h6
  have e1 : readIntField? prog.tags m17 (.ptr cBid 0) "internal_state" "level" =
      readIntField? prog.tags mc (.ptr dw.stBid 0) "internal_state" "level" := by
    unfold readIntField?; rw [hfe "level" 196 4 rfl rfl rfl (fun e n h => by cases h)
      (by intro i a b; simp only [dapiCopyMod]; omega)]
  have en : ∀ (f : String) (o z : Nat), (dcFd f).off = o → (dcFd f).sz = z →
      internalStateSchema.field? f = some (dcFd f) → (∀ e n, (dcFd f).ty.unqual ≠ .array e n) →
      (∀ i, o ≤ i → i < o + z → i < 5968 ∧ ¬ dapiCopyMod i) →
      readNatField? prog.tags m17 (.ptr cBid 0) "internal_state" f =
        readNatField? prog.tags mc (.ptr dw.stBid 0) "internal_state" f := fun f o z a b c d e => by
    unfold readNatField?; rw [hfe f o z a b c d e]
  have h1' := e1 ▸ h1
  have h2' := (en "matches" 5928 4 rfl rfl rfl (fun e n h => by cases h)
    (by intro i a b; simp only [dapiCopyMod]; omega)) ▸ h2
  have h3' := (en "w_size" 80 4 rfl rfl rfl (fun e n h => by cases h)
    (by intro i a b; simp only [dapiCopyMod]; omega)) ▸ h3
  have h4' := (en "hash_size" 132 4 rfl rfl rfl (fun e n h => by cases h)
    (by intro i a b; simp only [dapiCopyMod]; omega)) ▸ h4
  have h5' := (en "strstart" 172 4 rfl rfl rfl (fun e n h => by cases h)
    (by intro i a b; simp only [dapiCopyMod]; omega)) ▸ h5
  have h6' := (en "insert" 5932 4 rfl rfl rfl (fun e n h => by cases h)
    (by intro i a b; simp only [dapiCopyMod]; omega)) ▸ h6
  rw [r_ws] at h3'; injection h3' with e; subst e
  rw [r_hs] at h4'; injection h4' with e; subst e
  rw [hss0] at h5'; injection h5' with e; subst e
  rw [hins0] at h6'; injection h6' with e; subst e
  obtain ⟨hA, hB⟩ := hdw.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 level matches_ wsize hsize ss0 ins0 h1' h2' r_ws r_hs hss0 hins0
  obtain ⟨hSA, _⟩ := hsrc level matches_ hsize wsize ss0 ins0 h1' h2' r_hs r_ws hss0 hins0
  refine ⟨fun hl => validPrevChain_transport hhead_eq hprev_eq (dapi_cover hw0 hcnt) (hSA hl) (hA hl),
    fun hl => slidOnceValid_transport hhead_eq hprev_eq (dapi_cover hw0 hcnt) (hB hl)⟩


set_option maxHeartbeats 40000000 in
theorem dCopyCoreHeap_holds {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) : DCopyCoreHeap h userExt := by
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
  have hcbx := dCopyCb_holds h userExt mc os db doff sb soff dw cBid cblk mcp wsize hsize lit rvW rvP rvH rvB a1 m1 a2 m2 a3 m3 a4 m4 m5 m6 m7 m8 m9
    m10 m11 m12 m13 m14 m15 m16 m17 bW bP bH bB cnt pOutOff hlib htc_d hm0_db hdb_ne_err htc_s hdw hdt_s hsb_not hfresh
    hdb_ne_sb hdb_not_own hc_none hc_ge hnb hoth hcb hck hcp hcsz hcal hcba hcby r_ws r_hs r_lb hca1 hmut1 hca2 hmut2
    hca3 hmut3 hca4 hmut4 hsB hW hP hH hB hnext5 hoth5 hdbytes hmut6 hsD6 hmut7 hsB7 hbW hnext8 hoth8 hwcopy hbP hnext9
    hoth9 hcntf hpcopy hbH hnext10 hoth10 hhcopy hbB hpout hmut11 hsB11 hnext12 hoth12 hbcopy hmut13 hsB13 hnext14
    hoth14 hscopy hbm15 hld15 hbm16 hld16 hbm17 hld17
  subst hbW hbP hbH hbB
  have hok := internalStateLayoutOK_of_init h
  have hok_s := zStreamLayoutOK_of_init h
  obtain ⟨stblk, hstb, _⟩ := hdw.1.2.1
  obtain ⟨cb17, hcb17, hm17, hby17⟩ := hcbx stblk hstb
  have hsA := Zlib.Proof.TreesCore.DeflateStateInvCore.to_structAt_empty h hdw.1
  obtain ⟨blk', hb', _, hin', hal'⟩ := hsA.cell
  rw [hstb] at hb'; cases hb'
  have hba1 : stblk.baseAddr.toNat % 8 = 0 := by
    have := hal'; simp [Mem.isAligned, show internalStateSchema.align = 8 from rfl] at this; omega
  have hsz1 : 5968 ≤ stblk.size := by
    have := (inBounds_iff.mp hin').2; simpa [show internalStateSchema.size = 5968 from rfl] using this
  have hve : ∀ (o : Nat) (k : IntKind), o + k.bytes ≤ 5968 → (∀ t < k.bytes, ¬ dapiCopyMod (o + t)) →
      Sem.readVal prog.tags m17 cBid (Int64.ofNat o) (.int k) =
        Sem.readVal prog.tags mc dw.stBid (Int64.ofNat o) (.int k) := by
    intro o k hle hnm
    have ht : (Int64.ofNat o).toInt = (o : Int) := int64_ofNat_toInt_dw (by omega)
    refine readVal_cross_block hstb hcb17 hba1 (by rw [hm17.2.2.2.2]; omega) (by rw [ht]; omega)
      (by rw [ht, sizeofTy_int]; simp; omega) (by rw [ht, sizeofTy_int, hm17.1]; simp; omega)
      (fun e n hh => by cases hh) ?_
    intro t ht2
    rw [sizeofTy_int] at ht2
    rw [ht]; simp only [Int.toNat_natCast]
    exact hby17 _ (by omega) (hnm t ht2)
  have ri : ∀ (f : String) (o z : Nat), (dcFd f).off = o → (dcFd f).sz = z →
      internalStateSchema.field? f = some (dcFd f) → (∀ e n, (dcFd f).ty.unqual ≠ .array e n) →
      (∀ i, o ≤ i → i < o + z → i < 5968 ∧ ¬ dapiCopyMod i) →
      readIntField? prog.tags m17 (.ptr cBid 0) "internal_state" f =
        readIntField? prog.tags mc (.ptr dw.stBid 0) "internal_state" f := fun f o z a b c d e => by
    unfold readIntField?; rw [hfe f o z a b c d e]
  have rn : ∀ (f : String) (o z : Nat), (dcFd f).off = o → (dcFd f).sz = z →
      internalStateSchema.field? f = some (dcFd f) → (∀ e n, (dcFd f).ty.unqual ≠ .array e n) →
      (∀ i, o ≤ i → i < o + z → i < 5968 ∧ ¬ dapiCopyMod i) →
      readNatField? prog.tags m17 (.ptr cBid 0) "internal_state" f =
        readNatField? prog.tags mc (.ptr dw.stBid 0) "internal_state" f := fun f o z a b c d e => by
    unfold readNatField?; rw [hfe f o z a b c d e]
  -- distinctness of the five fresh blocks
  have hl4 : DCLive mc m4 cBid [.ptr bB 0, .ptr bH 0, .ptr bP 0, .ptr bW 0] :=
    ((((DCLive.init hc_none hoth hcb hck).alloc hca1 hmut1).alloc hca2 hmut2).alloc hca3 hmut3).alloc hca4 hmut4
  have hlv := hl4.2.2.2.1
  have hBc := (hlv _ (.head _) bB rfl).2.2
  have hHc := (hlv _ (.tail _ (.head _)) bH rfl).2.2
  have hPc := (hlv _ (.tail _ (.tail _ (.head _))) bP rfl).2.2
  have hWc := (hlv _ (.tail _ (.tail _ (.tail _ (.head _)))) bW rfl).2.2
  have hpw := hl4.2.2.2.2
  have hBH : bB ≠ bH := fun e => (List.pairwise_cons.mp hpw).1 _ (.head _) bB rfl (by rw [e])
  have hBP : bB ≠ bP := fun e => (List.pairwise_cons.mp hpw).1 _ (.tail _ (.head _)) bB rfl (by rw [e])
  have hBW : bB ≠ bW := fun e => (List.pairwise_cons.mp hpw).1 _ (.tail _ (.tail _ (.head _))) bB rfl (by rw [e])
  have hpw2 := (List.pairwise_cons.mp hpw).2
  have hHP : bH ≠ bP := fun e => (List.pairwise_cons.mp hpw2).1 _ (.head _) bH rfl (by rw [e])
  have hHW : bH ≠ bW := fun e => (List.pairwise_cons.mp hpw2).1 _ (.tail _ (.head _)) bH rfl (by rw [e])
  have hPW : bP ≠ bW := fun e =>
    (List.pairwise_cons.mp (List.pairwise_cons.mp hpw2).2).1 _ (.head _) bP rfl (by rw [e])
  obtain ⟨lmc, dmc, blmc, hl, hm, h1, h2, h3, h4, h5, b1, b2, b3, b4⟩ := hdw.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  exact ⟨lmc, dmc, blmc, hl, hm,
    (hve 2912 .i32 (by decide) (fun t ht => by have : t < 4 := ht; simp only [dapiCopyMod]; omega)).trans h1,
    (hve 2936 .i32 (by decide) (fun t ht => by have : t < 4 := ht; simp only [dapiCopyMod]; omega)).trans h2,
    (hve 2960 .i32 (by decide) (fun t ht => by have : t < 4 := ht; simp only [dapiCopyMod]; omega)).trans h3,
    (ri "heap_len" 5300 4 rfl rfl rfl (fun e n h => by cases h)
      (by intro i a b; simp only [dapiCopyMod]; omega)).trans h4,
    (ri "heap_max" 5304 4 rfl rfl rfl (fun e n h => by cases h)
      (by intro i a b; simp only [dapiCopyMod]; omega)).trans h5, b1, b2, b3, b4⟩


theorem deflateCopy_safe_of_groups' {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {userWrite : BlockSet} {userExt : ExtHandler}
    (h : InitLibzAllProps prog gEnv m0 os0) (gZ : DCopyCoreZ h userExt) (gStrm : DCopyCoreStrm h userExt)
    (gW : DCopyCoreW h userExt) (gPend : DCopyCorePend h userExt) (gDesc : DCopyCoreDesc h userExt)
    (gSym : DCopyCoreSym h userExt) :
    Zlib.Spec.ContractSafe prog gEnv (Zlib.Spec.zlibExt userExt)
      (ZlibInv prog gEnv m0 os0) userWrite Zlib.Deflate.deflateCopy_contract :=
  deflateCopy_safe_of_groups h gZ gStrm gW gPend gDesc (dCopyCoreHeap_holds h userExt)
    (dCopyCoreChain_holds h userExt) gSym

end Zlib.Proof.DeflateApi

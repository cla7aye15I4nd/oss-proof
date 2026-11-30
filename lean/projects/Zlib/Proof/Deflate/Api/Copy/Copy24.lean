import Zlib.Proof.Deflate.Api.Copy.Copy23

/-!
# `deflateCopy`: the window / hash / lazy-match group of the copy's core (`Zlib.Proof.DeflateApiCopy24`)
-/

namespace Zlib.Proof.DeflateApi

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate Zlib.Proof

set_option maxRecDepth 200000
set_option maxHeartbeats 800000

theorem zc_undef {m m' : Mem} {i s : BitVec 32} {b : BlockId} {blk : Block}
    (h : ZcallocPost m i s (.ptr b 0) m') (hb : m'.blocks b = some blk) : ∀ j, blk.bytes j = .undef := by
  rcases h with ⟨hbad, _⟩ | ⟨bid, blk0, he, _, _, _, hsome, _, _, _, _, _, hund, _⟩
  · cases hbad
  · injection he with e; subst e; rw [hsome] at hb; injection hb with e2; subst e2; exact hund

set_option maxHeartbeats 80000000 in
theorem dCopyCoreW_holds {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) : DCopyCoreW h userExt := by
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
  have hve' : ∀ (o : Nat) (ty : CTy), (∀ e n, ty.unqual ≠ .array e n) → o + sizeofTy prog.tags ty ≤ 5968 →
      (∀ t < sizeofTy prog.tags ty, ¬ dapiCopyMod (o + t)) →
      Sem.readVal prog.tags m17 cBid (Int64.ofNat o) ty = Sem.readVal prog.tags mc dw.stBid (Int64.ofNat o) ty := by
    intro o ty hna hle hnm
    have ht : (Int64.ofNat o).toInt = (o : Int) := int64_ofNat_toInt_dw (by omega)
    refine readVal_cross_block hstb hcb17 hba1 (by rw [hm17.2.2.2.2]; omega) (by rw [ht]; omega)
      (by rw [ht]; simp; omega) (by rw [ht, hm17.1]; simp; omega) hna ?_
    intro t ht2
    rw [ht]; simp only [Int.toNat_natCast]
    exact hby17 _ (by omega) (hnm t ht2)
  -- the state block at m13 .. m17
  obtain ⟨cb13, hcb13, _, hin13, hal13⟩ := hsB13.cell
  have hba13 : cb13.baseAddr.toNat % 8 = 0 := by
    have := hal13; simp [Mem.isAligned, show internalStateSchema.align = 8 from rfl] at this; omega
  have hsz13 : 5968 ≤ cb13.size := by
    have := (inBounds_iff.mp hin13).2; simpa [show internalStateSchema.size = 5968 from rfl] using this
  have hcb14 : m14.blocks cBid = some cb13 := (hoth14 cBid (Ne.symm hBc)).trans hcb13
  obtain ⟨cb15, hcb15, hme15, hby15⟩ := hbm15.blkRel cb13 hcb14
  obtain ⟨cb16, hcb16, hme16, hby16⟩ := hbm16.blkRel cb15 hcb15
  obtain ⟨cb17', hcb17', hme17, hby17'⟩ := hbm17.blkRel cb16 hcb16
  have hba15 : cb15.baseAddr.toNat % 8 = 0 := by rw [hme15.2.2.2.2]; exact hba13
  have hba16 : cb16.baseAddr.toNat % 8 = 0 := by rw [hme16.2.2.2.2]; exact hba15
  have hba17 : cb17'.baseAddr.toNat % 8 = 0 := by rw [hme17.2.2.2.2]; exact hba16
  have hsz15 : 5968 ≤ cb15.size := by rw [hme15.1]; exact hsz13
  have hsz16 : 5968 ≤ cb16.size := by rw [hme16.1]; exact hsz15
  have hsz17 : 5968 ≤ cb17'.size := by rw [hme17.1]; exact hsz16
  have tr : ∀ {mA mB : Mem} {bA bB' : Block} (o : Nat) (ty : CTy), mA.blocks cBid = some bA → mB.blocks cBid = some bB' →
      bA.baseAddr.toNat % 8 = 0 → bB'.baseAddr.toNat % 8 = 0 → 5968 ≤ bA.size → 5968 ≤ bB'.size →
      (∀ e n, ty.unqual ≠ .array e n) → o + sizeofTy prog.tags ty ≤ 5968 →
      (∀ t < sizeofTy prog.tags ty, bB'.bytes (o + t) = bA.bytes (o + t)) →
      Sem.readVal prog.tags mB cBid (Int64.ofNat o) ty = Sem.readVal prog.tags mA cBid (Int64.ofNat o) ty := by
    intro mA mB bA bB' o ty hA hB hbA hbB hsA hsB hna hle hby
    have ht : (Int64.ofNat o).toInt = (o : Int) := int64_ofNat_toInt_dw (by omega)
    refine readVal_cross_block hA hB hbA hbB (by rw [ht]; omega) (by rw [ht]; simp; omega) (by rw [ht]; simp; omega)
      hna ?_
    intro t ht2; rw [ht]; simp only [Int.toNat_natCast]; exact hby t ht2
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
  -- `window` block of the copy
  obtain ⟨hwN, blkW, blkW8, bytesW, hhw_src, hbW7, hrdW, hbW8, hwWr⟩ := hwcopy
  obtain ⟨bid1, blkW0, he1, _, _, _, hbW_a1, hbW_k, hbW_p, hbW_sz, hbW_al, hbW_ba, hbW_un, _⟩ :
      ∃ bid blk, Val.ptr bW 0 = .ptr bid 0 ∧
      mcp.blocks bid = none ∧ mcp.nextBlock ≤ bid ∧ a1.nextBlock = bid + 1 ∧ a1.blocks bid = some blk ∧
      blk.kind = .heap ∧ blk.perm = .rw ∧ blk.size = ((BitVec.ofNat 32 wsize).toNat * (BitVec.ofNat 32 2).toNat) % 2 ^ 32 ∧
      blk.align = 16 ∧ blk.baseAddr.toNat % 16 = 0 ∧ (∀ i, blk.bytes i = .undef) ∧ True := by
    rcases hca1 with ⟨hbad, _⟩ | ⟨bid, blk, he, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, _⟩
    · cases hbad
    · exact ⟨bid, blk, he, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, trivial⟩
  injection he1 with e1; subst e1
  have hbW7' : m7.blocks bW = some blkW0 := by
    rw [hmut7.2.1 bW hWc, hmut6.2.1 bW (hne_db _ hWn), hoth5 bW (hne_db _ hWn), hmut4.2.1 bW hWc]
    refine zc_keep hca4 ?_
    rw [hmut3.2.1 bW hWc]; refine zc_keep hca3 ?_
    rw [hmut2.2.1 bW hWc]; refine zc_keep hca2 ?_
    rw [hmut1.2.1 bW hWc]; exact hbW_a1
  rw [hbW7'] at hbW7; injection hbW7 with e; subst e
  have hBW' : bB ≠ bW := fun e => (List.pairwise_cons.mp hpw).1 _ (.tail _ (.tail _ (.head _))) bB rfl (by rw [e])
  have hbW17 : m17.blocks bW = some blkW8 := by
    rw [hbm17.otherEq bW hWc, hbm16.otherEq bW hWc, hbm15.otherEq bW hWc, hoth14 bW (Ne.symm hBW'),
      hmut13.2.1 bW hWc, hoth12 bW (Ne.symm hBW'), hmut11.2.1 bW hWc, hoth10 bW (Ne.symm hHW),
      hoth9 bW (Ne.symm hPW)]; exact hbW8
  -- source `W` group
  obtain ⟨wbits', wsz', wmask', winSize', w1, w2, w3, w4, w5, w6, w7, w8, w9, wwin, ⟨wblk0, hwb0, _, _, hwsz0, _⟩,
    wprv, _, _, hnp, ⟨insH', hbits', hsz'', hmask', hshift', hblk', g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11,
    g12, ghd, ghb, ghk, ghp, ghsz, ghal, ghba, ghv⟩,
    ⟨blockStart, matchLen, prevMatch, matchAvail, strstart', matchStart, lookahead, prevLen, maxChain, maxLazy,
    goodMatch, niceMatch, insert', slid, highWater, wblk, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13, l14,
    l15, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14⟩⟩ := hdw.1.2.2.2.2.2.2.2.2.2.2.2.2.1
  rw [r_ws] at w2; injection w2 with e; subst e
  rw [r_hs] at g3; injection g3 with e; subst e
  rw [hhw_src] at l15; injection l15 with e; subst e
  rw [q13] at hwb0; injection hwb0 with e; subst e
  have hwN16 : 2 * wsize ≤ blkW0.size := by
    rw [hbW_sz]; simp only [BitVec.toNat_ofNat]; omega
  have hstw_c : dw.winBid ≠ cBid := fun e => by rw [e, hc_none] at q13; cases q13
  have hstw_d : dw.winBid ≠ db := fun e => hdb_not_own (by rw [← e]; simp [DeflateWitness.ownedList])
  have hwin7 : m7.blocks dw.winBid = some wblk := by
    obtain ⟨a1', a2', a3', _⟩ := hmcx _ _ q13
    rw [hmut7.2.1 _ hstw_c, hmut6.2.1 _ hstw_d, hoth5 _ hstw_d]; exact hkeep4 _ _ q13
  have hbsW := dapi_readBytes_eq hwin7 hrdW
  have hcpW := dapi_bwa_copy hwWr hbsW
  -- pointer fields of the copy
  have pf : ∀ (f : String) (v : Val), internalStateSchema.field? f = some (dcFd f) →
      sizeofTy prog.tags (dcFd f).ty = 8 → (∀ e n, (dcFd f).ty.unqual ≠ .array e n) →
      (dcFd f).off + 8 ≤ 2904 →
      ((((dcAllocVals wsize hsize lit (.ptr bW 0) (.ptr bP 0) (.ptr bH 0) (.ptr bB 0)).set "strm" (.ptr db doff)).set
        "pending_out" (.ptr bB (Int64.ofNat pOutOff))).set "sym_buf" (.ptr bB (Int64.ofNat lit))) f = some v →
      readField? prog.tags m17 (.ptr cBid 0) "internal_state" f = some v := by
    intro f v hf hs8 hna hlt hv
    have hrv := hsB13.readField (fld := f) (fd := dcFd f) hf hv
    have hfl : fieldLayout? prog.tags (.structTy "internal_state") f = some ((dcFd f).off, (dcFd f).ty) := by
      have := hok.fieldLayoutSome _ (StructSchema.field?_mem hf).1
      rw [(StructSchema.field?_mem hf).2] at this; exact this
    unfold readField?; rw [hfl]; dsimp only [bind, Option.bind]
    have hoff : Int64.ofInt ((0 : Int64).toInt + ((dcFd f).off : Int)) = Int64.ofNat (dcFd f).off := by
      rw [show (0 : Int64).toInt = 0 from rfl, Int.zero_add]
      exact (congrArg Int64.ofBitVec (BitVec.ofInt_natCast 64 _)).symm.trans rfl
    rw [hoff] at hrv ⊢
    have e1 := tr (dcFd f).off (dcFd f).ty hcb14 hcb17' hba13 hba17 hsz13 hsz17 hna (by rw [hs8]; omega)
      (fun t ht => by
        rw [hs8] at ht
        rw [hby17' _ (by omega), hby16 _ (by omega), hby15 _ (by omega)])
    rw [e1, readVal_eq_of_blocks_eq prog.tags (hoth14 cBid (Ne.symm hBc))]
    exact hrv
  have s8 : ∀ el : CTy, sizeofTy prog.tags (.ptr el) = 8 := fun el => sizeofTy_ptr _ el
  have hB0 := hbH_sz
  refine ⟨wbits', wsize, wmask', winSize', ?_⟩
  refine ⟨(rn "w_bits" 84 4 rfl rfl rfl (fun e n h => by cases h) (by intro i a b; simp only [dapiCopyMod]; omega)).trans w1,
    (rn "w_size" 80 4 rfl rfl rfl (fun e n h => by cases h) (by intro i a b; simp only [dapiCopyMod]; omega)).trans r_ws,
    (rn "w_mask" 88 4 rfl rfl rfl (fun e n h => by cases h) (by intro i a b; simp only [dapiCopyMod]; omega)).trans w3,
    (rn "window_size" 104 8 rfl rfl rfl (fun e n h => by cases h) (by intro i a b; simp only [dapiCopyMod]; omega)).trans w4,
    w5, w6, w7, w8, w9, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact pf "window" _ rfl (by rw [← sizeofTy_unqual]; exact s8 _) (fun e n hh => by cases hh) (by decide)
      (by vc_field_vals_tac)
  · exact ⟨blkW8, hbW17, hwWr.1.2.2.2.1.trans hbW_k, hwWr.1.2.2.1.trans hbW_p, by rw [hwWr.1.1, w9]; exact hwN16,
      by rw [hwWr.1.2.1, hbW_al]; decide⟩
  · exact pf "prev" _ rfl (by rw [← sizeofTy_unqual]; exact s8 _) (fun e n hh => by cases hh) (by decide)
      (by vc_field_vals_tac)
  · exact ⟨_, hbP17, hwP.1.2.2.2.1.trans (by assumption), hwP.1.2.2.1.trans (by assumption),
      by rw [hwP.1.1, hbP_sz]; simp only [BitVec.toNat_ofNat]; omega, by rw [hwP.1.2.1]; simp_all⟩
  · intro pblk hp; rw [hbP17] at hp; injection hp with e; subst e
    rw [hwP.1.2.2.2.2]; omega
  · -- `prev` bytes: copied or `zcalloc` undefined
    obtain ⟨sblkP, hsP, hnpP⟩ := hnp
    rw [hpb0] at hsP; injection hsP with e; subst e
    refine ⟨_, hbP17, fun j hj => ?_⟩
    by_cases hjc : j < 2 * cnt
    · rw [hcpP j hjc]; exact hnpP j hj
    · left
      rw [hwP.2 j]
      split
      · rename_i hh; simp at hh; rw [dapi_readBytes_length hrdP] at hh; omega
      · exact zc_undef hca2 hbP_a2 j
  · exact ⟨insH', hbits', hsize, hmask', hshift', blkH10,
      (rn "ins_h" 128 4 rfl rfl rfl (fun e n h => by cases h) (by intro i a b; simp only [dapiCopyMod]; omega)).trans g1,
      (rn "hash_bits" 136 4 rfl rfl rfl (fun e n h => by cases h) (by intro i a b; simp only [dapiCopyMod]; omega)).trans g2,
      (rn "hash_size" 132 4 rfl rfl rfl (fun e n h => by cases h) (by intro i a b; simp only [dapiCopyMod]; omega)).trans r_hs,
      (rn "hash_mask" 140 4 rfl rfl rfl (fun e n h => by cases h) (by intro i a b; simp only [dapiCopyMod]; omega)).trans g4,
      (rn "hash_shift" 144 4 rfl rfl rfl (fun e n h => by cases h) (by intro i a b; simp only [dapiCopyMod]; omega)).trans g5,
      g6, g7, g8, g9, g10, g11, g12,
      pf "head" _ rfl (by rw [← sizeofTy_unqual]; exact s8 _) (fun e n hh => by cases hh) (by decide)
        (by vc_field_vals_tac),
      hbH17, hwH.1.2.2.2.1.trans (by assumption), hwH.1.2.2.1.trans (by assumption),
      by rw [hwH.1.1, hbH_sz]; simp only [BitVec.toNat_ofNat]; omega, by rw [hwH.1.2.1]; simp_all,
      by rw [hwH.1.2.2.2.2]; omega,
      fun i hi => by obtain ⟨hv, hrd, hb⟩ := ghv i hi; exact ⟨hv, (hhead_eq i hi).trans hrd, hb⟩⟩
  · exact ⟨blockStart, matchLen, prevMatch, matchAvail, strstart', matchStart, lookahead, prevLen, maxChain, maxLazy,
      goodMatch, niceMatch, insert', slid, hwN, blkW8,
      (ri "block_start" 152 8 rfl rfl rfl (fun e n h => by cases h) (by intro i a b; simp only [dapiCopyMod]; omega)).trans l1,
      (rn "match_length" 160 4 rfl rfl rfl (fun e n h => by cases h) (by intro i a b; simp only [dapiCopyMod]; omega)).trans l2,
      (rn "prev_match" 164 4 rfl rfl rfl (fun e n h => by cases h) (by intro i a b; simp only [dapiCopyMod]; omega)).trans l3,
      (ri "match_available" 168 4 rfl rfl rfl (fun e n h => by cases h) (by intro i a b; simp only [dapiCopyMod]; omega)).trans l4,
      (rn "strstart" 172 4 rfl rfl rfl (fun e n h => by cases h) (by intro i a b; simp only [dapiCopyMod]; omega)).trans l5,
      (rn "match_start" 176 4 rfl rfl rfl (fun e n h => by cases h) (by intro i a b; simp only [dapiCopyMod]; omega)).trans l6,
      (rn "lookahead" 180 4 rfl rfl rfl (fun e n h => by cases h) (by intro i a b; simp only [dapiCopyMod]; omega)).trans l7,
      (rn "prev_length" 184 4 rfl rfl rfl (fun e n h => by cases h) (by intro i a b; simp only [dapiCopyMod]; omega)).trans l8,
      (rn "max_chain_length" 188 4 rfl rfl rfl (fun e n h => by cases h) (by intro i a b; simp only [dapiCopyMod]; omega)).trans l9,
      (rn "max_lazy_match" 192 4 rfl rfl rfl (fun e n h => by cases h) (by intro i a b; simp only [dapiCopyMod]; omega)).trans l10,
      (rn "good_match" 204 4 rfl rfl rfl (fun e n h => by cases h) (by intro i a b; simp only [dapiCopyMod]; omega)).trans l11,
      (ri "nice_match" 208 4 rfl rfl rfl (fun e n h => by cases h) (by intro i a b; simp only [dapiCopyMod]; omega)).trans l12,
      (rn "insert" 5932 4 rfl rfl rfl (fun e n h => by cases h) (by intro i a b; simp only [dapiCopyMod]; omega)).trans l13,
      (ri "slid" 5960 4 rfl rfl rfl (fun e n h => by cases h) (by intro i a b; simp only [dapiCopyMod]; omega)).trans l14,
      (rn "high_water" 5952 8 rfl rfl rfl (fun e n h => by cases h) (by intro i a b; simp only [dapiCopyMod]; omega)).trans hhw_src,
      q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, hbW17,
      fun j hj => by rw [hcpW j hj]; exact q14 j hj⟩

end Zlib.Proof.DeflateApi

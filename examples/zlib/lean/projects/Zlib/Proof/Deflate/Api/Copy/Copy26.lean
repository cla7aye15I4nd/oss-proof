import Zlib.Proof.Deflate.Api.Copy.Copy25

/-!
# `deflateCopy`: the symbol-buffer / tree-frequency group of the copy's core (`Zlib.Proof.DeflateApiCopy26`),
and the closed `deflateCopy_safe`
-/

namespace Zlib.Proof.DeflateApi

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate Zlib.Proof

set_option maxRecDepth 200000
set_option maxHeartbeats 800000

theorem dapi_sym_at {b1 b2 : Block} {lit n : Nat}
    (h : ∀ x, lit ≤ x → x < lit + 3 * n → b2.bytes x = b1.bytes x) :
    ∀ k < n, symDistAt b2 lit k = symDistAt b1 lit k ∧ symLcAt b2 lit k = symLcAt b1 lit k := by
  intro k hk
  unfold symDistAt symLcAt
  rw [h (lit + 3 * k) (by omega) (by omega), h (lit + 3 * k + 1) (by omega) (by omega),
    h (lit + 3 * k + 2) (by omega) (by omega)]
  exact ⟨rfl, rfl⟩

theorem dapi_symLtree_congr {b1 b2 : Block} {lit n : Nat}
    (h : ∀ x, lit ≤ x → x < lit + 3 * n → b2.bytes x = b1.bytes x) :
    ∀ n' ≤ n, ∀ i, symLtreeFreq b2 lit n' i = symLtreeFreq b1 lit n' i := by
  intro n' hn' i
  induction n' with
  | zero => rfl
  | succ k ih =>
    obtain ⟨hd, hl⟩ := dapi_sym_at h k (by omega)
    simp only [symLtreeFreq, hd, hl, ih (by omega)]

theorem dapi_symDtree_congr {b1 b2 : Block} {lit n : Nat}
    (h : ∀ x, lit ≤ x → x < lit + 3 * n → b2.bytes x = b1.bytes x) :
    ∀ n' ≤ n, ∀ i, symDtreeFreq b2 lit n' i = symDtreeFreq b1 lit n' i := by
  intro n' hn' i
  induction n' with
  | zero => rfl
  | succ k ih =>
    obtain ⟨hd, _⟩ := dapi_sym_at h k (by omega)
    simp only [symDtreeFreq, hd, ih (by omega)]

set_option maxHeartbeats 80000000 in
theorem dCopyCoreSym_holds {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) : DCopyCoreSym h userExt := by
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
  -- pointer fields of the copy
  have pf : ∀ (f : String) (v : Val), internalStateSchema.field? f = some (dcFd f) →
      sizeofTy prog.tags (dcFd f).ty = 8 → (∀ e n, (dcFd f).ty.unqual ≠ .array e n) →
      ((dcFd f).off + 8 ≤ 2904 ∨ (2960 ≤ (dcFd f).off ∧ (dcFd f).off + 8 ≤ 5968)) →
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
  -- the destination pending buffer
  have hBW' : bB ≠ bW := fun e => (List.pairwise_cons.mp hpw).1 _ (.tail _ (.tail _ (.head _))) bB rfl (by rw [e])
  obtain ⟨bid4, blkB0, he4, _, _, _, hbB_a4, hbB_k, hbB_p, hbB_sz, hbB_al, hbB_ba, _, _⟩ :
      ∃ bid blk, Val.ptr bB 0 = .ptr bid 0 ∧
      m3.blocks bid = none ∧ m3.nextBlock ≤ bid ∧ a4.nextBlock = bid + 1 ∧ a4.blocks bid = some blk ∧
      blk.kind = .heap ∧ blk.perm = .rw ∧ blk.size = ((BitVec.ofNat 32 lit).toNat * (BitVec.ofNat 32 4).toNat) % 2 ^ 32 ∧
      blk.align = 16 ∧ blk.baseAddr.toNat % 16 = 0 ∧ (∀ i, blk.bytes i = .undef) ∧ True := by
    rcases hca4 with ⟨hbad, _⟩ | ⟨bid, blk, he, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, _⟩
    · cases hbad
    · exact ⟨bid, blk, he, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, trivial⟩
  injection he4 with e1; subst e1
  have hbB11' : m11.blocks bB = some blkB0 := by
    rw [hmut11.2.1 bB hBc, hoth10 bB hBH, hoth9 bB hBP, hoth8 bB hBW', hmut7.2.1 bB hBc,
      hmut6.2.1 bB (hne_db _ hBn), hoth5 bB (hne_db _ hBn), hmut4.2.1 bB hBc]; exact hbB_a4
  obtain ⟨pend, blkB, blkB12, bytesB, hpend_src, hbB11, hrdB, hbB12, hwB⟩ := hbcopy
  rw [hbB11'] at hbB11; injection hbB11 with e; subst e
  obtain ⟨sn, blkB13, blkB14, bytesS, hsn_src, hbB13, hrdS, hbB14, hwS⟩ := hscopy
  rw [hmut13.2.1 bB hBc, hbB12] at hbB13; injection hbB13 with e; subst e
  have hbB17 : m17.blocks bB = some blkB14 := by
    rw [hbm17.otherEq bB hBc, hbm16.otherEq bB hBc, hbm15.otherEq bB hBc]; exact hbB14
  -- source pending buffer
  obtain ⟨litBuf, pbufSize, pOutOff', pending, symNext, symEnd, optLen, staticLen, matches_, biBuf, biValid, biUsed,
    pblk, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12,
    hpblk, hpk, hpp, hpsz, hpal, hpby, hsby⟩ := hdw.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  rw [r_lb] at p1; injection p1 with e; subst e
  rw [hpend_src] at p5; injection p5 with e; subst e
  rw [hsn_src] at p7; injection p7 with e; subst e
  rw [hpout] at p4; injection p4 with e; injection e with _ e2
  have hpb_c : dw.pbufBid ≠ cBid := fun e => by rw [e, hc_none] at hpblk; cases hpblk
  have hpb_d : dw.pbufBid ≠ db := fun e => hdb_not_own (by rw [← e]; simp [DeflateWitness.ownedList])
  have hpb10 : m10.blocks dw.pbufBid = some pblk := by
    obtain ⟨x1, x2, x3, x4⟩ := hmcx _ _ hpblk
    rw [hoth10 _ x1, hoth9 _ x2]; exact hkeep8 _ _ hpblk hpb_d hpb_c
  have hpb11 : m11.blocks dw.pbufBid = some pblk := (hmut11.2.1 _ hpb_c).trans hpb10
  have hpb13 : m13.blocks dw.pbufBid = some pblk := by
    obtain ⟨x1, x2, x3, x4⟩ := hmcx _ _ hpblk
    rw [hmut13.2.1 _ hpb_c, hoth12 _ x4]; exact hpb11
  have hplt := pblk.sizeLt
  rw [ptrDiffLimit_val] at hplt
  have hoP : (Int64.ofNat pOutOff).toInt.toNat = pOutOff' := by rw [e2, int64_ofNat_toInt_dw (by omega)]; rfl
  have hoL : (Int64.ofNat lit).toInt.toNat = lit := by rw [int64_ofNat_toInt_dw (by omega)]; rfl
  have hbs_eq : ∀ {m : Mem} {b : BlockId} {blk : Block} {off : Int64} {n : Nat} {bs : List MemByte},
      m.blocks b = some blk → m.readBytes b off n = some bs →
      bs = (List.range n).map (fun i => blk.bytes (off.toInt.toNat + i)) := by
    intro m b blk off n bs hb h
    unfold Mem.readBytes at h; rw [hb] at h
    by_cases hin : Mem.inBounds blk off n = true
    · simp [hin] at h; exact h.symm
    · simp [hin] at h
      rw [show (guard False : Option Unit) = none from rfl] at h; cases h
  have hbB := hbs_eq hpb11 hrdB
  have hbS := hbs_eq hpb13 hrdS
  have cpy : ∀ {blk blk' src : Block} {off : Int64} {bs : List MemByte} {n : Nat},
      BlockWrittenAt blk blk' off bs → bs = (List.range n).map (fun i => src.bytes (off.toInt.toNat + i)) →
      ∀ x, (off.toInt.toNat ≤ x ∧ x < off.toInt.toNat + n → blk'.bytes x = src.bytes x) ∧
        (¬ (off.toInt.toNat ≤ x ∧ x < off.toInt.toNat + n) → blk'.bytes x = blk.bytes x) := by
    intro blk blk' src off bs n hw hbs x
    have hlen : bs.length = n := by rw [hbs]; simp
    refine ⟨fun hx => ?_, fun hx => ?_⟩
    · rw [hw.2 x]
      split
      · rw [hbs]
        simp only [List.getElem?_map, List.getElem?_range (show x - off.toInt.toNat < n by omega), Option.map_some,
          Option.getD_some]
        congr 1; omega
      · rename_i hh; rw [hlen] at hh; exact absurd hx hh
    · rw [hw.2 x]
      split
      · rename_i hh; rw [hlen] at hh; exact absurd hh hx
      · rfl
  have hfin : ∀ x, ((pOutOff' ≤ x ∧ x < pOutOff' + pend) ∨ (lit ≤ x ∧ x < lit + sn)) →
      blkB14.bytes x = pblk.bytes x := by
    intro x hx
    by_cases hs : lit ≤ x ∧ x < lit + sn
    · exact (cpy hwS hbS x).1 (by rw [hoL]; exact hs)
    · rw [(cpy hwS hbS x).2 (by rw [hoL]; exact hs)]
      rcases hx with hx | hx
      · exact (cpy hwB hbB x).1 (by rw [hoP]; exact hx)
      · exact absurd hx hs
  obtain ⟨litBuf', symNext', optLen', staticLen', pblk', t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12⟩ :=
    hdw.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  rw [r_lb] at t1; injection t1 with e; subst e
  rw [hsn_src] at t2; injection t2 with e; subst e
  rw [hpblk] at t5; injection t5 with e; subst e
  have hby : ∀ x, lit ≤ x → x < lit + 3 * (sn / 3) → blkB14.bytes x = pblk.bytes x := fun x h1 h2 =>
    hfin x (Or.inr ⟨h1, by omega⟩)
  refine ⟨lit, sn, optLen', staticLen', blkB14,
    (rn "lit_bufsize" 5896 4 rfl rfl rfl (fun e n h => by cases h) (by intro i a b; simp only [dapiCopyMod]; omega)).trans r_lb,
    (rn "sym_next" 5900 4 rfl rfl rfl (fun e n h => by cases h) (by intro i a b; simp only [dapiCopyMod]; omega)).trans hsn_src,
    (rn "opt_len" 5912 8 rfl rfl rfl (fun e n h => by cases h) (by intro i a b; simp only [dapiCopyMod]; omega)).trans t3,
    (rn "static_len" 5920 8 rfl rfl rfl (fun e n h => by cases h) (by intro i a b; simp only [dapiCopyMod]; omega)).trans t4,
    hbB17, t6, t7, t8, fun k hk => ?_, fun i hi => ?_, fun i hi => ?_, fun i hi => ?_⟩
  · rw [(dapi_sym_at hby k hk).1]; exact t9 k hk
  · rw [dapi_symLtree_congr hby _ (Nat.le_refl _) i]
    exact (hve _ .u16 (by show _ + 2 ≤ _; omega)
      (fun t ht => by have : t < 2 := ht; simp only [dapiCopyMod]; omega)).trans (t10 i hi)
  · rw [dapi_symDtree_congr hby _ (Nat.le_refl _) i]
    exact (hve _ .u16 (by show _ + 2 ≤ _; omega)
      (fun t ht => by have : t < 2 := ht; simp only [dapiCopyMod]; omega)).trans (t11 i hi)
  · exact (hve _ .u16 (by show _ + 2 ≤ _; omega)
      (fun t ht => by have : t < 2 := ht; simp only [dapiCopyMod]; omega)).trans (t12 i hi)

/-- `deflateCopy` is safe: no remaining hypotheses. -/
theorem deflateCopy_safe {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {userWrite : BlockSet} {userExt : ExtHandler}
    (h : InitLibzAllProps prog gEnv m0 os0) :
    Zlib.Spec.ContractSafe prog gEnv (Zlib.Spec.zlibExt userExt)
      (ZlibInv prog gEnv m0 os0) userWrite Zlib.Deflate.deflateCopy_contract :=
  deflateCopy_safe_of_groups3 h (dCopyCoreW_holds h userExt) (dCopyCorePend_holds h userExt)
    (dCopyCoreSym_holds h userExt)

end Zlib.Proof.DeflateApi

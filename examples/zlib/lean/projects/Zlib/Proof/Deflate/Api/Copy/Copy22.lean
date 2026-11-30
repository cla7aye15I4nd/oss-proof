import Zlib.Proof.Deflate.Api.Copy.Copy21

/-!
# `deflateCopy`: the tree-descriptor and `strm` groups of the copy's core (`Zlib.Proof.DeflateApiCopy22`)
-/

namespace Zlib.Proof.DeflateApi

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate Zlib.Proof

set_option maxRecDepth 200000
set_option maxHeartbeats 800000

set_option maxHeartbeats 40000000 in
theorem dCopyCoreDesc_holds {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) : DCopyCoreDesc h userExt := by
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
  obtain ⟨b1, b2, b3, hg1, hg2, hg3, r1, r2, r3, r4, r5, r6⟩ := hdw.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hp8 : ∀ el : CTy, sizeofTy prog.tags (.ptr el) = 8 := fun el => sizeofTy_ptr _ el
  have nm : ∀ (o : Nat) (el : CTy), (∀ t < 8, ¬ dapiCopyMod (o + t)) →
      ∀ t < sizeofTy prog.tags (.ptr el), ¬ dapiCopyMod (o + t) := fun o el h t ht => h t (by rw [hp8] at ht; exact ht)
  refine ⟨b1, b2, b3, hg1, hg2, hg3, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- `l_desc.dyn_tree`, written at m15
    have e1 := tr 2904 (.ptr ctDataCTy) hcb15 hcb17' hba15 hba17 hsz15 hsz17 (fun e n hh => by cases hh)
      (by rw [hp8]; omega) (fun t ht => by
        rw [hp8] at ht
        rw [hby17' _ (by omega), hby16 _ (by omega)])
    exact e1.trans (hld15 (.ptr ctDataCTy) ctDataCTy rfl)
  · exact (hve' 2920 _ (fun e n hh => by cases hh) (by rw [hp8]; omega)
      (nm 2920 _ (fun t ht => by simp only [dapiCopyMod]; omega))).trans r2
  · have e1 := tr 2928 (.ptr ctDataCTy) hcb16 hcb17' hba16 hba17 hsz16 hsz17 (fun e n hh => by cases hh)
      (by rw [hp8]; omega) (fun t ht => by
        rw [hp8] at ht
        rw [hby17' _ (by omega)])
    exact e1.trans (hld16 (.ptr ctDataCTy) ctDataCTy rfl)
  · exact (hve' 2944 _ (fun e n hh => by cases hh) (by rw [hp8]; omega)
      (nm 2944 _ (fun t ht => by simp only [dapiCopyMod]; omega))).trans r4
  · exact hld17 (.ptr ctDataCTy) ctDataCTy rfl
  · exact (hve' 2968 _ (fun e n hh => by cases hh) (by rw [hp8]; omega)
      (nm 2968 _ (fun t ht => by simp only [dapiCopyMod]; omega))).trans r6


set_option maxHeartbeats 40000000 in
theorem dCopyCoreStrm_holds {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) : DCopyCoreStrm h userExt := by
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
  have hrv := hsB13.readField (fld := "strm") (fd := dcFd "strm") rfl (by vc_field_vals_tac)
  have hfl : fieldLayout? prog.tags (.structTy "internal_state") "strm" = some ((dcFd "strm").off, (dcFd "strm").ty) := by
    have hf : internalStateSchema.field? "strm" = some (dcFd "strm") := rfl
    exact hok.fieldLayoutSome _ (StructSchema.field?_mem hf).1
  show readField? prog.tags m17 (.ptr cBid 0) "internal_state" "strm" = some (.ptr db doff)
  unfold readField?; rw [hfl]; dsimp only [bind, Option.bind]
  have hoff : Int64.ofInt ((0 : Int64).toInt + ((dcFd "strm").off : Int)) = Int64.ofNat 0 := rfl
  rw [hoff] at hrv ⊢
  have hp8 : sizeofTy prog.tags (dcFd "strm").ty = 8 := by
    rw [← sizeofTy_unqual, show (dcFd "strm").ty.unqual = CTy.ptr (.typedef "z_stream" (.structTy "z_stream_s")) from rfl,
      sizeofTy_ptr]
  have e1 := tr 0 (dcFd "strm").ty (hcb14) hcb17' hba13 hba17 hsz13 hsz17 (fun e n hh => by cases hh)
    (by rw [hp8]; omega) (fun t ht => by
      rw [hp8] at ht
      rw [hby17' _ (by omega), hby16 _ (by omega), hby15 _ (by omega)])
  rw [e1, readVal_eq_of_blocks_eq prog.tags (hoth14 cBid (Ne.symm hBc))]
  exact hrv


theorem deflateCopy_safe_of_groups2 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {userWrite : BlockSet} {userExt : ExtHandler}
    (h : InitLibzAllProps prog gEnv m0 os0) (gZ : DCopyCoreZ h userExt)
    (gW : DCopyCoreW h userExt) (gPend : DCopyCorePend h userExt) (gSym : DCopyCoreSym h userExt) :
    Zlib.Spec.ContractSafe prog gEnv (Zlib.Spec.zlibExt userExt)
      (ZlibInv prog gEnv m0 os0) userWrite Zlib.Deflate.deflateCopy_contract :=
  deflateCopy_safe_of_groups' h gZ (dCopyCoreStrm_holds h userExt) gW gPend (dCopyCoreDesc_holds h userExt) gSym

end Zlib.Proof.DeflateApi

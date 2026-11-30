import Zlib.Proof.Deflate.Api.Copy.Copy16

/-!
# `deflateCopy`: the copy's `data_type` (`Zlib.Proof.DeflateApiCopy17`), proving `DCopyFinalDt`
-/

namespace Zlib.Proof.DeflateApi

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate Zlib.Proof

set_option maxRecDepth 200000
set_option maxHeartbeats 800000

theorem dapi_readVal_int_cross {tags : TypeEnv} {m1 m2 : Mem} {b1 b2 : BlockId} {blk1 blk2 : Block}
    {off1 off2 : Int64} {k : IntKind}
    (hb1 : m1.blocks b1 = some blk1) (hb2 : m2.blocks b2 = some blk2)
    (hal : Mem.isAligned blk2 off2 k.align = Mem.isAligned blk1 off1 k.align)
    (hin1 : Mem.inBounds blk1 off1 k.bytes = true) (hin2 : Mem.inBounds blk2 off2 k.bytes = true)
    (hbytes : ∀ i < k.bytes, blk2.bytes (off2.toInt.toNat + i) = blk1.bytes (off1.toInt.toNat + i)) :
    Sem.readVal tags m2 b2 off2 (.int k) = Sem.readVal tags m1 b1 off1 (.int k) := by
  have hrb : m2.readBytes b2 off2 k.bytes = m1.readBytes b1 off1 k.bytes := by
    unfold Mem.readBytes
    rw [hb1, hb2]
    dsimp only [bind, Option.bind]
    rw [hin1, hin2]
    simp only [guard_true, pure, Pure.pure, Option.some.injEq]
    apply List.map_congr_left
    intro i hi
    exact hbytes i (List.mem_range.mp hi)
  unfold Sem.readVal
  simp only [CTy.unqual, CTy.intKind?, hb1, hb2, hal, bind, Option.bind]
  congr 2; funext _; rw [hrb]

theorem dapi_aligned_shift {blk : Block} {off : Int64} {c : Nat}
    (h : Mem.isAligned blk off 8 = true) (hc : c % 4 = 0) (hlt : off.toInt + c < 2 ^ 63) :
    Mem.isAligned blk (Int64.ofInt (off.toInt + c)) 4 = true := by
  unfold Mem.isAligned at h ⊢
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h ⊢
  obtain ⟨⟨h0, _⟩, h8⟩ := h
  have e : (Int64.ofInt (off.toInt + c)).toInt = off.toInt + c := int64_ofInt_toInt (by omega) hlt
  rw [e]
  refine ⟨⟨by omega, by decide⟩, ?_⟩
  omega

set_option maxHeartbeats 40000000 in
theorem dCopyFinalDt_holds {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) : DCopyFinalDt h userExt := by
  intro mc os db doff sb soff dw cBid cblk mcp wsize hsize lit rvW rvP rvH rvB a1 m1 a2 m2 a3 m3 a4 m4 m5 m6 m7 m8 m9
    m10 m11 m12 m13 m14 m15 m16 m17 bW bP bH bB cnt pOutOff hlib htc_d hm0_db hdb_ne_err htc_s hdw hdt_s hsb_not hfresh
    hdb_ne_sb hdb_not_own hc_none hc_ge hnb hoth hcb hck hcp hcsz hcal hcba hcby r_ws r_hs r_lb hca1 hmut1 hca2 hmut2
    hca3 hmut3 hca4 hmut4 hsB hW hP hH hB hnext5 hoth5 hdbytes hmut6 hsD6 hmut7 hsB7 hbW hnext8 hoth8 hwcopy hbP hnext9
    hoth9 hcntf hpcopy hbH hnext10 hoth10 hhcopy hbB hpout hmut11 hsB11 hnext12 hoth12 hbcopy hmut13 hsB13 hnext14
    hoth14 hscopy hbm15 hld15 hbm16 hld16 hbm17 hld17
  subst hbW hbP hbH hbB
  have hok_s := zStreamLayoutOK_of_init h
  have hl4 : DCLive mc m4 cBid [.ptr bB 0, .ptr bH 0, .ptr bP 0, .ptr bW 0] :=
    ((((DCLive.init hc_none hoth hcb hck).alloc hca1 hmut1).alloc hca2 hmut2).alloc hca3 hmut3).alloc hca4 hmut4
  have hlv := hl4.2.2.2.1
  obtain ⟨_, hBn, _⟩ := hlv _ (.head _) bB rfl
  obtain ⟨_, hHn, _⟩ := hlv _ (.tail _ (.head _)) bH rfl
  obtain ⟨_, hPn, _⟩ := hlv _ (.tail _ (.tail _ (.head _))) bP rfl
  obtain ⟨_, hWn, _⟩ := hlv _ (.tail _ (.tail _ (.tail _ (.head _)))) bW rfl
  obtain ⟨_, _, dblk0, hdp, hdb0, _, hdin, hdal⟩ := id htc_d
  cases hdp
  obtain ⟨_, _, sblk, hsp, hsb0, _, hsin, hsal⟩ := id htc_s
  cases hsp
  have hne_mc : ∀ x y, mc.blocks x = none → mc.blocks y ≠ none → x ≠ y := fun x y hx hy e => hy (e ▸ hx)
  have hdb_some : mc.blocks db ≠ none := by rw [hdb0]; exact Option.some_ne_none _
  have hdW := hne_mc _ _ hWn hdb_some
  have hdP := hne_mc _ _ hPn hdb_some
  have hdH := hne_mc _ _ hHn hdb_some
  have hdB := hne_mc _ _ hBn hdb_some
  have hdC := hne_mc _ _ hc_none hdb_some
  have hdb4 : m4.blocks db = mc.blocks db := hl4.2.2.1 db (Ne.symm hdC) (fun v hv hvx => by
    obtain ⟨_, hn, _⟩ := hlv v hv db hvx; rw [hdb0] at hn; cases hn)
  have hsb_some : mc.blocks sb ≠ none := by rw [hsb0]; exact Option.some_ne_none _
  have hsC := hne_mc _ _ hc_none hsb_some
  have hsb4 : m4.blocks sb = mc.blocks sb := hl4.2.2.1 sb (Ne.symm hsC) (fun v hv hvx => by
    obtain ⟨_, hn, _⟩ := hlv v hv sb hvx; rw [hsb0] at hn; cases hn)
  have hdb17 : m17.blocks db = m6.blocks db := by
    rw [hbm17.otherEq db (Ne.symm hdC), hbm16.otherEq db (Ne.symm hdC), hbm15.otherEq db (Ne.symm hdC),
      hoth14 db (Ne.symm hdB), hmut13.2.1 db (Ne.symm hdC), hoth12 db (Ne.symm hdB), hmut11.2.1 db (Ne.symm hdC),
      hoth10 db (Ne.symm hdH), hoth9 db (Ne.symm hdP), hoth8 db (Ne.symm hdW), hmut7.2.1 db (Ne.symm hdC)]
  obtain ⟨dblk, dblk5, bytes, hd4, hrb, hd5, hwd⟩ := hdbytes
  rw [hdb4, hdb0] at hd4; injection hd4 with e; subst e
  obtain ⟨dblk6, hd6, hm6, hby6⟩ := hmut6.2.2 dblk5 hd5
  have hblen := dapi_readBytes_length hrb
  have hzs : sizeofTy prog.tags (CTy.structTy "z_stream_s") = 112 := hok_s.sizeEq
  have hza : alignofTy prog.tags (CTy.structTy "z_stream_s") = 8 := hok_s.alignEq
  rw [hzs] at hdin hsin
  rw [hza] at hdal hsal
  obtain ⟨hd0, hdsz⟩ := inBounds_iff.mp hdin
  obtain ⟨hs0, hssz⟩ := inBounds_iff.mp hsin
  have hdlt := dblk0.sizeLt
  have hslt := sblk.sizeLt
  rw [ptrDiffLimit_val] at hdlt hslt
  have ed : (Int64.ofInt (doff.toInt + ((88 : Nat) : Int))).toInt = doff.toInt + 88 := int64_ofInt_toInt (by omega) (by omega)
  have es : (Int64.ofInt (soff.toInt + ((88 : Nat) : Int))).toInt = soff.toInt + 88 := int64_ofInt_toInt (by omega) (by omega)
  have hrbs : bytes = (List.range 112).map (fun i => sblk.bytes (soff.toInt.toNat + i)) := by
    unfold Mem.readBytes at hrb; rw [hsb4, hsb0] at hrb
    simp [hsin] at hrb; exact hrb.symm
  have hcross : Sem.readVal prog.tags m17 db (Int64.ofInt (doff.toInt + ((88 : Nat) : Int))) (.int .i32) =
      Sem.readVal prog.tags mc sb (Int64.ofInt (soff.toInt + ((88 : Nat) : Int))) (.int .i32) := by
    refine dapi_readVal_int_cross hsb0 (hdb17.trans hd6) ?_ ?_ ?_ ?_
    · have h1 := dapi_aligned_shift (c := 88) hsal (by decide) (by omega)
      have h2 := dapi_aligned_shift (c := 88) (blk := dblk6)
        (by unfold Mem.isAligned at hdal ⊢; rw [(hwd.1.trans hm6).2.2.2.2]; exact hdal) (by decide) (by omega)
      rw [show IntKind.i32.align = 4 from rfl, h1, h2]
    · exact inBounds_iff.mpr ⟨by rw [es]; omega, by rw [es]; show _ + 4 ≤ _; omega⟩
    · exact inBounds_iff.mpr ⟨by rw [ed]; omega, by rw [ed, (hwd.1.trans hm6).1]; show _ + 4 ≤ _; omega⟩
    · intro i hi
      have hi4 : i < 4 := hi
      rw [ed, es]
      have j1 : (doff.toInt + 88).toNat + i = doff.toInt.toNat + (88 + i) := by omega
      have j2 : (soff.toInt + 88).toNat + i = soff.toInt.toNat + (88 + i) := by omega
      rw [j1, j2, hby6 _ (by omega), hwd.2]
      split
      · rw [hrbs]
        simp only [Nat.add_sub_cancel_left, List.getElem?_map, List.getElem?_range (show 88 + i < 112 by omega),
          Option.map_some, Option.getD_some]
      · rename_i hh; exact absurd ⟨by omega, by rw [hblen]; omega⟩ hh
  obtain ⟨⟨dt, hdt⟩, _⟩ := hdt_s
  have hfl : fieldLayout? prog.tags (.structTy "z_stream_s") "data_type" = some (88, .int .i32) := by
    have hf : zStreamSchema.field? "data_type" = some ⟨"data_type", 88, .int .i32, 4, 4⟩ := rfl
    obtain ⟨hmem, hname⟩ := StructSchema.field?_mem hf
    have := hok_s.fieldLayoutSome _ hmem
    exact this
  refine ⟨dt, ?_⟩
  unfold readIntField? readField? at hdt ⊢
  rw [hfl] at hdt ⊢
  dsimp only [bind, Option.bind] at hdt ⊢
  rw [hcross]; exact hdt

theorem deflateCopy_safe_of_state {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {userWrite : BlockSet} {userExt : ExtHandler}
    (h : InitLibzAllProps prog gEnv m0 os0) (hst : DCopyFinalState h userExt) (hslc : DCopyFinalSlack h userExt) :
    Zlib.Spec.ContractSafe prog gEnv (Zlib.Spec.zlibExt userExt)
      (ZlibInv prog gEnv m0 os0) userWrite Zlib.Deflate.deflateCopy_contract :=
  deflateCopy_safe_of_finalInv h (dCopyFinalInv_of h userExt hst (dCopyFinalDt_holds h userExt) hslc)

end Zlib.Proof.DeflateApi

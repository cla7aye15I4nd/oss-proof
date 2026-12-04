import Zlib.Proof.Deflate.Api.Copy.Copy22

/-!
# `deflateCopy`: the destination stream's `zalloc` / `zfree` / `opaque` / `adler` (`Zlib.Proof.DeflateApiCopy23`)

The destination `z_stream` is a byte copy of the source outside `state`, so these fields read the same
values (`dapi_readVal_cross2`: a read at two different offsets with equal bytes and alignment).
-/

namespace Zlib.Proof.DeflateApi

open C99 Machine C99.Sem C99.Proof VCGen Zlib.Spec Zlib.Deflate Zlib.Proof

set_option maxRecDepth 200000
set_option maxHeartbeats 800000

theorem dapi_readVal_cross2 {tags : TypeEnv} {m1 m2 : Mem} {b1 b2 : BlockId}
    {blk1 blk2 : Block} {off1 off2 : Int64} {ty : CTy}
    (hb1 : m1.blocks b1 = some blk1) (hb2 : m2.blocks b2 = some blk2)
    (hal : ∀ al, al ∣ 8 → Mem.isAligned blk2 off2 al = Mem.isAligned blk1 off1 al)
    (hoff1 : 0 ≤ off1.toInt) (hoff2 : 0 ≤ off2.toInt)
    (hfit1 : off1.toInt.toNat + sizeofTy tags ty ≤ blk1.size)
    (hfit2 : off2.toInt.toNat + sizeofTy tags ty ≤ blk2.size)
    (hna : ∀ e n, ty.unqual ≠ .array e n)
    (hbytes : ∀ i < sizeofTy tags ty,
      blk2.bytes (off2.toInt.toNat + i) = blk1.bytes (off1.toInt.toNat + i)) :
    Sem.readVal tags m2 b2 off2 ty = Sem.readVal tags m1 b1 off1 ty := by
  have hrb : ∀ len, len ≤ sizeofTy tags ty →
      m2.readBytes b2 off2 len = m1.readBytes b1 off1 len := by
    intro len hlen
    unfold Mem.readBytes
    rw [hb1, hb2]
    dsimp only [bind, Option.bind]
    have hi1 : Mem.inBounds blk1 off1 len = true := inBounds_iff.mpr ⟨hoff1, by omega⟩
    have hi2 : Mem.inBounds blk2 off2 len = true := inBounds_iff.mpr ⟨hoff2, by omega⟩
    rw [hi1, hi2]
    simp only [guard_true, pure, Pure.pure, Option.some.injEq]
    apply List.map_congr_left
    intro i hi
    exact hbytes i (Nat.lt_of_lt_of_le (List.mem_range.mp hi) hlen)
  have hal8 := hal 8 (Nat.dvd_refl 8)
  unfold Sem.readVal
  cases hu : ty.unqual with
  | «int» k =>
    have hle : k.bytes ≤ sizeofTy tags ty := by
      rw [← sizeofTy_unqual, hu, sizeofTy_int]; exact Nat.le_refl _
    simp only [CTy.unqual, CTy.intKind?, hb1, hb2, hal _ (intKind_align_dvd8 k), bind, Option.bind]
    congr 2; funext _; rw [hrb k.bytes hle]
  | ptr _ =>
    have hle : 8 ≤ sizeofTy tags ty := by
      rw [← sizeofTy_unqual, hu, sizeofTy_ptr]; exact Nat.le_refl _
    simp only [hb1, hb2, hal8, bind, Option.bind]
    congr 2; funext _; rw [hrb 8 hle]
  | array e n => exact absurd hu (hna e n)
  | enumTy _ isU =>
    cases isU <;>
    · simp only [CTy.unqual, CTy.intKind?, hb1, hb2, ↓reduceIte, Bool.false_eq_true,
        hal _ (intKind_align_dvd8 .u32), hal _ (intKind_align_dvd8 .i32), bind, Option.bind]
      congr 2; funext _
      rw [hrb _ (by rw [← sizeofTy_unqual, hu, sizeofTy_enum_intKind]; exact Nat.le_refl _)]
  | fnPtr _ _ _ =>
    have hle : 8 ≤ sizeofTy tags ty := by
      rw [← sizeofTy_unqual, hu]; exact Nat.le_of_eq (sizeofTy_fnPtr_bytes _ _ _ _).symm
    simp only [hb1, hb2, hal8, bind, Option.bind]
    congr 2; funext _; rw [hrb 8 hle]
  | bitField base w sh =>
    have hle : (sh + w + 7) / 8 ≤ sizeofTy tags ty := by
      rw [← sizeofTy_unqual, hu]; simp [sizeofTy, sizeofAux]
    simp only [CTy.intKind?, bind, Option.bind]
    simp only [hrb _ hle]
  | vaList =>
    have hle : 24 ≤ sizeofTy tags ty := by
      rw [← sizeofTy_unqual, hu]; unfold sizeofTy sizeofAux; decide
    have e := sizeofTy_unqual tags ty
    rw [hu] at e
    dsimp only
    rw [hrb _ (by omega)]
  | bool =>
    have hle : 1 ≤ sizeofTy tags ty := by
      rw [← sizeofTy_unqual, hu]; unfold sizeofTy sizeofAux; decide
    simp only [bind, Option.bind]; rw [hrb 1 hle]
  | flt fk =>
    dsimp only
    cases hik : Sem.fltIntKind? fk with
    | none => simp only [bind, Option.bind]
    | some ik =>
      have hle : ik.bytes ≤ sizeofTy tags ty := by
        rw [← sizeofTy_unqual, hu]; cases fk <;> simp [Sem.fltIntKind?] at hik <;> subst hik <;> unfold sizeofTy sizeofAux <;> decide
      simp only [hb1, hb2, hal _ (intKind_align_dvd8 ik), bind, Option.bind]
      congr 2; funext _; rw [hrb ik.bytes hle]
  | _ => rfl

set_option maxHeartbeats 40000000 in
theorem dCopyCoreZ_holds {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) : DCopyCoreZ h userExt := by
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
  have hzf : ∀ (fld : String) (fd : FieldDesc), zStreamSchema.field? fld = some fd →
      (∀ e n, fd.ty.unqual ≠ .array e n) → fd.off % 8 = 0 → fd.sz ≤ 8 → 64 ≤ fd.off → fd.off + fd.sz ≤ 112 →
      readField? prog.tags m17 (.ptr db doff) "z_stream_s" fld =
        readField? prog.tags mc (.ptr sb soff) "z_stream_s" fld := by
    intro fld fd hf hna h8 hsz hlo hhi
    obtain ⟨hmem, hname⟩ := StructSchema.field?_mem hf
    have hfl := hok_s.fieldLayoutSome fd hmem
    rw [hname] at hfl
    have hsz_fd := (hok_s.fieldSizesAligns fd hmem).1
    unfold readField?
    rw [show (CTy.structTy "z_stream_s") = zStreamSchema.ty from rfl, hfl]
    dsimp only [bind, Option.bind]
    have ed : (Int64.ofInt (doff.toInt + (fd.off : Int))).toInt = doff.toInt + fd.off :=
      int64_ofInt_toInt (by omega) (by omega)
    have es : (Int64.ofInt (soff.toInt + (fd.off : Int))).toInt = soff.toInt + fd.off :=
      int64_ofInt_toInt (by omega) (by omega)
    have hmd := hwd.1.trans hm6
    have hdal' : (dblk6.baseAddr.toNat + doff.toInt.toNat) % 8 = 0 := by
      unfold Mem.isAligned at hdal; rw [hmd.2.2.2.2]
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hdal; exact hdal.2
    have hsal' : (sblk.baseAddr.toNat + soff.toInt.toNat) % 8 = 0 := by
      unfold Mem.isAligned at hsal
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hsal; exact hsal.2
    refine dapi_readVal_cross2 hsb0 (hdb17.trans hd6) (fun al hal => ?_) (by rw [es]; omega) (by rw [ed]; omega)
      (by rw [es, hsz_fd]; omega) (by rw [ed, hsz_fd, hmd.1]; omega) hna ?_
    · have h1 : Mem.isAligned dblk6 (Int64.ofInt (doff.toInt + (fd.off : Int))) al = true := by
        unfold Mem.isAligned; rw [ed]
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
        obtain ⟨c, hc⟩ := hal
        refine ⟨⟨by omega, Nat.pos_of_ne_zero (fun h0 => by subst h0; omega)⟩, ?_⟩
        have : (dblk6.baseAddr.toNat + (doff.toInt + fd.off).toNat) % 8 = 0 := by omega
        exact Nat.mod_eq_zero_of_dvd (Nat.dvd_trans ⟨c, hc⟩ (Nat.dvd_of_mod_eq_zero this))
      have h2 : Mem.isAligned sblk (Int64.ofInt (soff.toInt + (fd.off : Int))) al = true := by
        unfold Mem.isAligned; rw [es]
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
        obtain ⟨c, hc⟩ := hal
        refine ⟨⟨by omega, Nat.pos_of_ne_zero (fun h0 => by subst h0; omega)⟩, ?_⟩
        have : (sblk.baseAddr.toNat + (soff.toInt + fd.off).toNat) % 8 = 0 := by omega
        exact Nat.mod_eq_zero_of_dvd (Nat.dvd_trans ⟨c, hc⟩ (Nat.dvd_of_mod_eq_zero this))
      rw [h1, h2]
    · intro i hi
      rw [hsz_fd] at hi
      rw [ed, es]
      have j1 : (doff.toInt + fd.off).toNat + i = doff.toInt.toNat + (fd.off + i) := by omega
      have j2 : (soff.toInt + fd.off).toNat + i = soff.toInt.toNat + (fd.off + i) := by omega
      rw [j1, j2, hby6 _ (by omega), hwd.2]
      split
      · rw [hrbs]
        simp only [Nat.add_sub_cancel_left, List.getElem?_map, List.getElem?_range (show fd.off + i < 112 by omega),
          Option.map_some, Option.getD_some]
      · rename_i hh; exact absurd ⟨by omega, by rw [hblen]; omega⟩ hh
  obtain ⟨_, _, _, hza, hzf', ⟨op, hop, hop2⟩, ⟨ad, had⟩, _⟩ := hdw.1
  refine ⟨?_, ?_, ⟨op, ?_, hop2⟩, ⟨ad, ?_⟩⟩
  · show readField? prog.tags m17 (.ptr db doff) "z_stream_s" "zalloc" = some (.fnPtr "zcalloc")
    rw [hzf "zalloc" _ rfl (fun e n hh => by cases hh) (by decide) (by decide) (by decide) (by decide)]; exact hza
  · show readField? prog.tags m17 (.ptr db doff) "z_stream_s" "zfree" = some (.fnPtr "zcfree")
    rw [hzf "zfree" _ rfl (fun e n hh => by cases hh) (by decide) (by decide) (by decide) (by decide)]; exact hzf'
  · rw [hzf "opaque" _ rfl (fun e n hh => by cases hh) (by decide) (by decide) (by decide) (by decide)]; exact hop
  · unfold readNatField? at had ⊢
    rw [hzf "adler" _ rfl (fun e n hh => by cases hh) (by decide) (by decide) (by decide) (by decide)]; exact had

theorem deflateCopy_safe_of_groups3 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {userWrite : BlockSet} {userExt : ExtHandler}
    (h : InitLibzAllProps prog gEnv m0 os0)
    (gW : DCopyCoreW h userExt) (gPend : DCopyCorePend h userExt) (gSym : DCopyCoreSym h userExt) :
    Zlib.Spec.ContractSafe prog gEnv (Zlib.Spec.zlibExt userExt)
      (ZlibInv prog gEnv m0 os0) userWrite Zlib.Deflate.deflateCopy_contract :=
  deflateCopy_safe_of_groups2 h (dCopyCoreZ_holds h userExt) gW gPend gSym

end Zlib.Proof.DeflateApi

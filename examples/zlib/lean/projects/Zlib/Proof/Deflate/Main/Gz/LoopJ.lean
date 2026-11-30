import Zlib.Proof.Deflate.Main.Gz.LoopI

/-!
# `deflate()` NAME / COMMENT byte copy — `DMGzIfOutN` across the two local steps (`Zlib.Proof.DeflateMainGzLoopJ`)
-/

namespace Zlib.Proof.DeflateMainGz

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate Zlib.Proof Zlib.Proof.DeflateMainTrl

set_option maxRecDepth 200000
set_option maxHeartbeats 3200000
set_option linter.unusedSimpArgs false

theorem dmg_ifoutN_gziV {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (i : Nat) (hi1 : 2 ≤ i) (hi3 : i ≤ 3)
    {m mc m3 : Mem} {os : OSState} {sb : BlockId} {soff : Int64} {flush : BitVec IntKind.i32.bits}
    {st : BlockId} {lf : Int} {dw : DeflateWitness} (hc : DMGzCtx prog gEnv m0 os0 m mc m3 os sb soff flush st lf dw)
    {mm m9 : Mem} (hi : DMGzIfOutN prog gEnv m0 os0 m3 mm os sb soff flush dw lf i)
    (hm9 : MemMutRange mm m9 dw.stBid 64 72)
    {gv : Nat} (hgv : gv < 2 ^ 64)
    (hr9 : readField? prog.tags m9 (.ptr dw.stBid 0) "internal_state" "gzindex" = some (.int .u64 (BitVec.ofNat 64 gv))) :
    DMGzIfOutN prog gEnv m0 os0 m3 m9 os sb soff flush dw lf i ∧
    readNatField? prog.tags m9 (.ptr dw.stBid 0) "internal_state" "gzindex" = some gv := by
  obtain ⟨hpre, hx, f1, f2, hmu, hlibc, hst, hno, hao, hlf, hmut, hrd, hdw, hinv, hinv3⟩ := hc
  subst hdw
  have hmid := hi.1
  obtain ⟨Fwr3, Fin3, Ftc, ⟨sblk, hsblk, hsbp⟩, ⟨to_, hto⟩, _, Fout, Fsbo, Ffresh, Fne⟩ :=
    dmt_ctx hpre hao hmu hlibc hmut hinv hinv3 hmid
  have hinvm := hmid.2.2.1
  have hxm := hmid.2.2.2.1
  have hlibm : LibGlobalsOk prog gEnv m0 os0 mm os := hmid.1.1.2.1
  obtain ⟨nOm, aOm, aIm, aO3, s_nom, s_aom, s_aim, s_ao3, haOm, hslm, hgzeq⟩ := dmt_mid_reads hmid
  have hA3 : ∀ aO, readNatField? prog.tags m3 (.ptr sb soff) "z_stream_s" "avail_out" = some aO → aO ≠ 0 :=
    fun aO h1 h0 => dmt_ao3 hpre hmu hmut hinv hao (by rw [h1, h0])
  have hstO : dw.stBid ∈ dw.ownedList := by simp [DeflateWitness.ownedList]
  have hpbO : dw.pbufBid ∈ dw.ownedList := by simp [DeflateWitness.ownedList]
  have hhdO : dw.headBid ∈ dw.ownedList := by simp [DeflateWitness.ownedList]
  have hsbst : sb ≠ dw.stBid := fun e => Fsbo (e ▸ hstO)
  have hsbpb : sb ≠ dw.pbufBid := fun e => Fsbo (e ▸ hpbO)
  have hnd := hinvm.1.1
  simp only [DeflateWitness.ownedList, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
  obtain ⟨⟨_, _, hsthd, _⟩, _⟩ := hnd
  have hpbst : dw.headBid ≠ dw.pbufBid := by
    intro e; have hn := hinvm.1.1; simp [DeflateWitness.ownedList, e] at hn
  have hs0 : 0 ≤ soff.toInt := by
    rcases Ftc with ⟨_, _, blk, hp, _, _, hin, _⟩; cases hp; exact (inBounds_iff.mp hin).1
  have hs1 : soff.toInt + 112 < 2 ^ 63 := by
    obtain ⟨blk, _, _, hin, _⟩ := (Zlib.Proof.typedCell_to_structAt_zStream h Ftc).cell
    have := (inBounds_iff.mp hin).2
    have hlim := blk.sizeLt; rw [ptrDiffLimit_val] at hlim
    rw [show zStreamSchema.size = 112 from rfl] at this; omega
  obtain ⟨hsbne, hm0sb⟩ : sb ≠ os.errnoBlk ∧ (m0.blocks sb).isNone = true := by
    obtain ⟨hlib0, sp, fl, hargs, hstx⟩ := hpre
    injection hargs with e1 _
    rcases hstx with hbad | ⟨sb', soff', dw0, _, _, _, _, _, _, hpt, _, _, _, _, _, _, _, _, _, _, _, hm0, hne0, _⟩
    · subst hbad; cases e1
    subst hpt; injection e1 with e1 e2; subst e1 e2
    exact ⟨by rw [hlib0.2.2.errnoBlkEq]; exact hne0, hm0⟩
  have hwrA : ∀ nO aO, readField? prog.tags mm (.ptr sb soff) "z_stream_s" "next_out" = some nO →
      readNatField? prog.tags mm (.ptr sb soff) "z_stream_s" "avail_out" = some aO → aO ≠ 0 →
      Writable mm nO aO ∧ DisjointFrom nO (fun b => b ∈ dw.ownedList ∨ b = sb) := by
    intro nO aO h1 h2 h3
    obtain ⟨hd', hw⟩ := Fout nO aO h1 h2
    exact ⟨hw.resolve_left h3, hd'⟩
  have hsm := hi.2.1
  obtain ⟨owned, hd, _, _, hown, hgzm, hready, _, _, hcase⟩ := id hi.2.2.1
  have hkL : dmgK i ∈ ([69, 73, 91, 103] : List Int) := by
    rcases (show i = 2 ∨ i = 3 by omega) with rfl | rfl <;> decide
  have hnn : hd ≠ .null := fun e => by subst e; exact hinvm.2.1.2.1 hgzm _ hsm hkL
  have hgz3 : readField? prog.tags m3 (.ptr dw.stBid 0) "internal_state" "gzhead" = some hd := by
    rw [hgzeq]; exact hgzm
  obtain ⟨st0, hst0, _⟩ := hinvm.owned_heap _ hstO
  have hTs := dmg_gzi_rf h hm9 hst0 Fne
  have hgi9 : readNatField? prog.tags m9 (.ptr dw.stBid 0) "internal_state" "gzindex" = some gv := by
    unfold readNatField?; rw [hr9]; simp [IntKind.signed, Nat.mod_eq_of_lt hgv]
  have hinv9 := dmg_inv_after_gzidx h hinvm Fsbo Fne hm9 hgi9
  have hl := dmt_local_mut "gzindex" hlibm hinvm hslm Ffresh hm9 hinv9 hTs (by simp [restSlackFields])
    (by decide) (fun w hw hw0 => ⟨w, by unfold readIntField? at hw ⊢; rw [hTs _ (by decide)]; exact hw, hw0⟩)
  have hst09 := dmg_step_local hinvm Fsbo hsblk s_nom s_aom hl
  have hZ : ∀ fld, readField? prog.tags m9 (.ptr sb soff) "z_stream_s" fld =
      readField? prog.tags mm (.ptr sb soff) "z_stream_s" fld := fun _ => readField?_congr_block _ (hm9.2.1 sb hsbst)
  have hpost := dmt_compose (-2) hmid.1 hinv3 Fwr3 Fin3 hst09 (by
    intro aI aI' aO aO'' wrap0 hd0 _ _ _ _ _ h6'
    have hnn' : hd0 ≠ .null := fun hn => by rw [hn, hgz3] at h6'; injection h6' with e; exact hnn e
    exact ⟨fun _ => by decide, fun _ _ _ _ _ hr => absurd hr (by decide), fun hn => absurd hn hnn',
      fun hn => absurd hn hnn'⟩)
  have hhd9 : m9.blocks dw.headBid = mm.blocks dw.headBid := hm9.2.1 _ (Ne.symm hsthd)
  have hxB : DMExtra prog gEnv m0 m9 [.ptr sb soff, .int .i32 flush] := by
    refine dmg_extra_tr hxm hinvm hinv9 (fun fld hm => hTs fld (fun e => by subst e; simp [dmgXFields] at hm)) (fun z hz => ?_) hhd9
      (fun _ => (hTs _ (by decide)).trans hi.2.2.2.2.2)
    unfold readIntField? at hz; rw [hTs _ (by decide)] at hz
    obtain ⟨sv, hsv⟩ : ∃ sv, readIntField? prog.tags mm (.ptr dw.stBid 0) "internal_state" "status" = some sv :=
      ⟨_, hsm⟩
    exact hinvm.2.1.1 _ z hsm (by unfold readIntField?; exact hz)
      (by rcases (show i = 2 ∨ i = 3 by omega) with rfl | rfl <;> decide)
  have hlf9 : readIntField? prog.tags m9 (.ptr dw.stBid 0) "internal_state" "last_flush" = some flush.toInt := by
    have := hmid.2.2.2.2.1
    unfold readIntField? at this ⊢; rw [hTs _ (by decide)]; exact this
  have hs9 : readIntField? prog.tags m9 (.ptr dw.stBid 0) "internal_state" "status" = some (dmgK i) := by
    unfold readIntField? at hsm ⊢; rw [hTs _ (by decide)]; exact hsm
  refine ⟨⟨⟨hpost, fun sb2 soff2 dw2 fl aI0 aI9 aO0 aO9 ha' hi' hg _ _ _ _ _ _ _ _ => ?_, hinv9, hxB, hlf9,
      hmid.2.2.2.2.2.1, fun h6' => ?_, hmid.2.2.2.2.2.2.2.1, fun _ => dmt_symRest0 hinv3 (by dmg_sym0), fun he => hst09.errno (hmid.errno he)⟩, hs9,
      dmg_hdrNB_tr hi.2.2.1 (hTs _ (by decide)) (hZ _) (by unfold readNatField?; rw [hZ _])
        (fun owned' b hown' hnb hbs _ => hm9.2.1 b (fun e => hnb (hown' _ (e ▸ hstO)))),
      fun hg _ _ _ _ _ _ _ => (by rw [hgz3] at hg; injection hg with e; exact absurd e hnn),
      by unfold readNatField?; rw [hTs _ (by decide)]; exact hi.2.2.2.2.1, (hTs _ (by decide)).trans hi.2.2.2.2.2⟩,
      hgi9⟩
  · obtain ⟨rfl, rfl, rfl⟩ := dm_args_inj ha'
    have e := deflateStateInv_unique_de hinv3 hi'; subst e
    rw [hgz3] at hg; injection hg with e; exact absurd e hnn
  · rw [hs9] at h6'; injection h6' with e
    rcases (show i = 2 ∨ i = 3 by omega) with rfl | rfl <;> exact absurd e (by decide)



theorem dmg_ifoutN_bytes {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (i : Nat) (hi1 : 2 ≤ i) (hi3 : i ≤ 3)
    {m mc m3 : Mem} {os : OSState} {sb : BlockId} {soff : Int64} {flush : BitVec IntKind.i32.bits}
    {st : BlockId} {lf : Int} {dw : DeflateWitness} (hc : DMGzCtx prog gEnv m0 os0 m mc m3 os sb soff flush st lf dw)
    {mm m9 : Mem} (hi : DMGzIfOutN prog gEnv m0 os0 m3 mm os sb soff flush dw lf i)
    {k : Nat} (hbo : DMGzBytesOut prog gEnv m0 os0 mm m9 os sb soff dw k) :
    DMGzIfOutN prog gEnv m0 os0 m3 m9 os sb soff flush dw lf i := by
  obtain ⟨hpre, hx, f1, f2, hmu, hlibc, hst, hno, hao, hlf, hmut, hrd, hdw, hinv, hinv3⟩ := hc
  subst hdw
  have hmid := hi.1
  obtain ⟨Fwr3, Fin3, Ftc, ⟨sblk, hsblk, hsbp⟩, ⟨to_, hto⟩, _, Fout, Fsbo, Ffresh, Fne⟩ :=
    dmt_ctx hpre hao hmu hlibc hmut hinv hinv3 hmid
  have hinvm := hmid.2.2.1
  have hxm := hmid.2.2.2.1
  have hlibm : LibGlobalsOk prog gEnv m0 os0 mm os := hmid.1.1.2.1
  obtain ⟨nOm, aOm, aIm, aO3, s_nom, s_aom, s_aim, s_ao3, haOm, hslm, hgzeq⟩ := dmt_mid_reads hmid
  have hA3 : ∀ aO, readNatField? prog.tags m3 (.ptr sb soff) "z_stream_s" "avail_out" = some aO → aO ≠ 0 :=
    fun aO h1 h0 => dmt_ao3 hpre hmu hmut hinv hao (by rw [h1, h0])
  have hstO : dw.stBid ∈ dw.ownedList := by simp [DeflateWitness.ownedList]
  have hpbO : dw.pbufBid ∈ dw.ownedList := by simp [DeflateWitness.ownedList]
  have hhdO : dw.headBid ∈ dw.ownedList := by simp [DeflateWitness.ownedList]
  have hsbst : sb ≠ dw.stBid := fun e => Fsbo (e ▸ hstO)
  have hsbpb : sb ≠ dw.pbufBid := fun e => Fsbo (e ▸ hpbO)
  have hnd := hinvm.1.1
  simp only [DeflateWitness.ownedList, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
  obtain ⟨⟨_, _, hsthd, _⟩, _⟩ := hnd
  have hpbst : dw.headBid ≠ dw.pbufBid := by
    intro e; have hn := hinvm.1.1; simp [DeflateWitness.ownedList, e] at hn
  have hs0 : 0 ≤ soff.toInt := by
    rcases Ftc with ⟨_, _, blk, hp, _, _, hin, _⟩; cases hp; exact (inBounds_iff.mp hin).1
  have hs1 : soff.toInt + 112 < 2 ^ 63 := by
    obtain ⟨blk, _, _, hin, _⟩ := (Zlib.Proof.typedCell_to_structAt_zStream h Ftc).cell
    have := (inBounds_iff.mp hin).2
    have hlim := blk.sizeLt; rw [ptrDiffLimit_val] at hlim
    rw [show zStreamSchema.size = 112 from rfl] at this; omega
  obtain ⟨hsbne, hm0sb⟩ : sb ≠ os.errnoBlk ∧ (m0.blocks sb).isNone = true := by
    obtain ⟨hlib0, sp, fl, hargs, hstx⟩ := hpre
    injection hargs with e1 _
    rcases hstx with hbad | ⟨sb', soff', dw0, _, _, _, _, _, _, hpt, _, _, _, _, _, _, _, _, _, _, _, hm0, hne0, _⟩
    · subst hbad; cases e1
    subst hpt; injection e1 with e1 e2; subst e1 e2
    exact ⟨by rw [hlib0.2.2.errnoBlkEq]; exact hne0, hm0⟩
  have hwrA : ∀ nO aO, readField? prog.tags mm (.ptr sb soff) "z_stream_s" "next_out" = some nO →
      readNatField? prog.tags mm (.ptr sb soff) "z_stream_s" "avail_out" = some aO → aO ≠ 0 →
      Writable mm nO aO ∧ DisjointFrom nO (fun b => b ∈ dw.ownedList ∨ b = sb) := by
    intro nO aO h1 h2 h3
    obtain ⟨hd', hw⟩ := Fout nO aO h1 h2
    exact ⟨hw.resolve_left h3, hd'⟩
  have hsm := hi.2.1
  obtain ⟨owned, hd, _, _, hown, hgzm, hready, _, _, hcase⟩ := id hi.2.2.1
  have hkL : dmgK i ∈ ([69, 73, 91, 103] : List Int) := by
    rcases (show i = 2 ∨ i = 3 by omega) with rfl | rfl <;> decide
  have hnn : hd ≠ .null := fun e => by subst e; exact hinvm.2.1.2.1 hgzm _ hsm hkL
  have hgz3 : readField? prog.tags m3 (.ptr dw.stBid 0) "internal_state" "gzhead" = some hd := by
    rw [hgzeq]; exact hgzm
  have hTs : ∀ fld, fld ≠ "pending" → readField? prog.tags m9 (.ptr dw.stBid 0) "internal_state" fld =
      readField? prog.tags mm (.ptr dw.stBid 0) "internal_state" fld := hbo.2.2.2.1
  have hinv9 := hbo.2.1
  have hl := dmt_local_bytes hslm hbo.1 hbo.2.1 hbo.2.2.2.1 hbo.2.2.2.2.1 hbo.2.2.2.2.2.2.1
  have hst09 := dmg_step_local hinvm Fsbo hsblk s_nom s_aom hl
  have hZ : ∀ fld, readField? prog.tags m9 (.ptr sb soff) "z_stream_s" fld =
      readField? prog.tags mm (.ptr sb soff) "z_stream_s" fld :=
    fun _ => readField?_congr_block _ (dmg_bo_blk hbo (by simp [hsblk]) hsbst hsbpb)
  have hpost := dmt_compose (-2) hmid.1 hinv3 Fwr3 Fin3 hst09 (by
    intro aI aI' aO aO'' wrap0 hd0 _ _ _ _ _ h6'
    have hnn' : hd0 ≠ .null := fun hn => by rw [hn, hgz3] at h6'; injection h6' with e; exact hnn e
    exact ⟨fun _ => by decide, fun _ _ _ _ _ hr => absurd hr (by decide), fun hn => absurd hn hnn',
      fun hn => absurd hn hnn'⟩)
  have hhd9 : m9.blocks dw.headBid = mm.blocks dw.headBid := by
    obtain ⟨hdb, hdbS, _⟩ := hinvm.owned_heap _ hhdO
    exact dmg_bo_blk hbo (by simp [hdbS]) (Ne.symm hsthd) hpbst
  have hxB : DMExtra prog gEnv m0 m9 [.ptr sb soff, .int .i32 flush] := by
    refine dmg_extra_tr hxm hinvm hinv9 (fun fld hm => hTs fld (fun e => by subst e; simp [dmgXFields] at hm)) (fun z hz => ?_) hhd9
      (fun _ => (hTs _ (by decide)).trans hi.2.2.2.2.2)
    unfold readIntField? at hz; rw [hTs _ (by decide)] at hz
    obtain ⟨sv, hsv⟩ : ∃ sv, readIntField? prog.tags mm (.ptr dw.stBid 0) "internal_state" "status" = some sv :=
      ⟨_, hsm⟩
    exact hinvm.2.1.1 _ z hsm (by unfold readIntField?; exact hz)
      (by rcases (show i = 2 ∨ i = 3 by omega) with rfl | rfl <;> decide)
  have hlf9 : readIntField? prog.tags m9 (.ptr dw.stBid 0) "internal_state" "last_flush" = some flush.toInt := by
    have := hmid.2.2.2.2.1
    unfold readIntField? at this ⊢; rw [hTs _ (by decide)]; exact this
  have hs9 : readIntField? prog.tags m9 (.ptr dw.stBid 0) "internal_state" "status" = some (dmgK i) := by
    unfold readIntField? at hsm ⊢; rw [hTs _ (by decide)]; exact hsm
  refine ⟨⟨hpost, fun sb2 soff2 dw2 fl aI0 aI9 aO0 aO9 ha' hi' hg _ _ _ _ _ _ _ _ => ?_, hinv9, hxB, hlf9,
      hmid.2.2.2.2.2.1, fun h6' => ?_, hmid.2.2.2.2.2.2.2.1, fun _ => dmt_symRest0 hinv3 (by dmg_sym0), fun he => hst09.errno (hmid.errno he)⟩, hs9,
      dmg_hdrNB_tr hi.2.2.1 (hTs _ (by decide)) (hZ _) (by unfold readNatField?; rw [hZ _])
        (fun owned' b hown' hnb hbs hsm' => dmg_bo_blk hbo hsm' (fun e => hnb (hown' _ (e ▸ hstO)))
          (fun e => hnb (hown' _ (e ▸ hpbO)))),
      fun hg _ _ _ _ _ _ _ => (by rw [hgz3] at hg; injection hg with e; exact absurd e hnn),
      by unfold readNatField?; rw [hTs _ (by decide)]; exact hi.2.2.2.2.1, (hTs _ (by decide)).trans hi.2.2.2.2.2⟩
  · obtain ⟨rfl, rfl, rfl⟩ := dm_args_inj ha'
    have e := deflateStateInv_unique_de hinv3 hi'; subst e
    rw [hgz3] at hg; injection hg with e; exact absurd e hnn
  · rw [hs9] at h6'; injection h6' with e
    rcases (show i = 2 ∨ i = 3 by omega) with rfl | rfl <;> exact absurd e (by decide)



end Zlib.Proof.DeflateMainGz

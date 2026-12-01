import Zlib.Proof.Deflate.Main.Gz.LoopC

/-!
# `deflate()` NAME / COMMENT — `DMGzIfOutN` across an `adler` update (`Zlib.Proof.DeflateMainGzLoopD`)
-/

namespace Zlib.Proof.DeflateMainGz

open C99 Machine C99.Sem C99.Proof VCGen Zlib.Spec Zlib.Deflate Zlib.Proof Zlib.Proof.DeflateMainTrl

set_option maxRecDepth 200000
set_option maxHeartbeats 3200000
set_option linter.unusedSimpArgs false

theorem dmg_hdrNB_tr {prog : Prog} {mA mB : Mem} {sb : BlockId} {soff : Int64} {dw : DeflateWitness}
    (hA : dmgHdrNB prog mA sb soff dw)
    (hgz : readField? prog.tags mB (.ptr dw.stBid 0) "internal_state" "gzhead" =
      readField? prog.tags mA (.ptr dw.stBid 0) "internal_state" "gzhead")
    (hno : readField? prog.tags mB (.ptr sb soff) "z_stream_s" "next_out" =
      readField? prog.tags mA (.ptr sb soff) "z_stream_s" "next_out")
    (hao : readNatField? prog.tags mB (.ptr sb soff) "z_stream_s" "avail_out" =
      readNatField? prog.tags mA (.ptr sb soff) "z_stream_s" "avail_out")
    (hblk : ∀ (owned : BlockSet) b, (∀ x ∈ dw.ownedList, owned x) → ¬ owned b → b ≠ sb →
      (mA.blocks b).isSome = true → mB.blocks b = mA.blocks b) :
    dmgHdrNB prog mB sb soff dw := by
  obtain ⟨owned, hd, nO, aO, hown, hgzA, hready, hnoA, haoA, hcase⟩ := hA
  rcases hready with rfl | ⟨htc, hdj, ⟨tv, htv⟩, ⟨tmv, htm⟩, ⟨osv, hosv⟩, ⟨hcv, hhc⟩, ⟨ep, elen, hep, hel, hepr⟩,
    ⟨np, hnp, hnpc, hnpd⟩, ⟨cp, hcp, hcpc, hcpd⟩⟩
  · exact ⟨owned, .null, nO, aO, hown, hgz.trans hgzA, Or.inl rfl, hno.trans hnoA, hao.trans haoA, Or.inl rfl⟩
  rcases hcase with h0 | ⟨hdS, hdO⟩
  · subst h0; rcases htc with ⟨_, _, _, hp, _⟩; cases hp
  obtain ⟨hb, ho, rfl⟩ : ∃ hb ho, hd = .ptr hb ho := by
    rcases htc with ⟨b, o, _, hp, _⟩; exact ⟨b, o, hp⟩
  have hbS : hb ≠ sb := fun e => hdS.1 hb rfl (by rw [e]; rfl)
  have hbO : ¬ owned hb := hdj hb rfl
  have hHB : mB.blocks hb = mA.blocks hb := hblk owned hb hown hbO hbS (by
    rcases htc with ⟨b, o, blk, hp, hb', _⟩; cases hp; simp [hb'])
  have rF : ∀ fld, readField? prog.tags mB (.ptr hb ho) "gz_header_s" fld =
      readField? prog.tags mA (.ptr hb ho) "gz_header_s" fld := fun _ => readField?_congr_block _ hHB
  have rN : ∀ fld, readNatField? prog.tags mB (.ptr hb ho) "gz_header_s" fld =
      readNatField? prog.tags mA (.ptr hb ho) "gz_header_s" fld := fun _ => readNatField?_congr_block _ hHB
  have hcs : ∀ p, (p = .null ∨ CString mA p) → DisjointFrom p owned →
      PtrDisjoint p (.ptr sb soff) → (p = .null ∨ CString mB p) := by
    intro p hpc hpd hps
    rcases hpc with h0 | ⟨b, o, len, rfl, hl⟩
    · exact Or.inl h0
    · refine Or.inr ⟨b, o, len, rfl, strlenAt_congr_block (hblk owned b hown (hpd b rfl) ?_ (dmg_strlen_some hl)) hl⟩
      exact fun e => hps b rfl (by rw [e]; rfl)
  refine ⟨owned, .ptr hb ho, nO, aO, hown, hgz.trans hgzA, Or.inr ⟨?_, hdj, ⟨tv, (rF _).trans htv⟩,
    ⟨tmv, (rF _).trans htm⟩, ⟨osv, (rF _).trans hosv⟩, ⟨hcv, (rF _).trans hhc⟩,
    ⟨ep, elen, (rF _).trans hep, fun hne => (rN _).trans (hel hne), ?_⟩, ⟨np, (rF _).trans hnp,
      hcs np hnpc hnpd (hdS.2.2.1 np hnp), hnpd⟩,
    ⟨cp, (rF _).trans hcp, hcs cp hcpc hcpd (hdS.2.2.2 cp hcp), hcpd⟩⟩, hno.trans hnoA, hao.trans haoA,
    Or.inr ⟨?_, ?_⟩⟩
  · rcases htc with ⟨b, o, blk, hp, hb', h1', h2', h3'⟩; cases hp; exact ⟨_, _, blk, rfl, hHB.trans hb', h1', h2', h3'⟩
  · rcases hepr with h0 | ⟨hr, hd'⟩
    · exact Or.inl h0
    · refine Or.inr ⟨?_, hd'⟩
      rcases hr with ⟨b, o, blk, hp, hb', hin, hby⟩
      subst hp
      exact ⟨b, o, blk, rfl, (hblk owned b hown (hd' b rfl) (fun e => hdS.2.1 _ hep b rfl (by rw [e]; rfl))
        (by simp [hb'])).trans hb', hin, hby⟩
  · exact ⟨fun b hb' => hdS.1 b hb', fun ep' h => hdS.2.1 ep' ((rF _).symm.trans h),
      fun np' h => hdS.2.2.1 np' ((rF _).symm.trans h), fun cp' h => hdS.2.2.2 cp' ((rF _).symm.trans h)⟩
  · rcases hdO with h0 | ⟨d1, d2, d3, d4⟩
    · exact Or.inl h0
    · exact Or.inr ⟨d1, fun ep' h => d2 ep' ((rF _).symm.trans h), fun np' h => d3 np' ((rF _).symm.trans h),
        fun cp' h => d4 cp' ((rF _).symm.trans h)⟩

theorem dmg_ifoutN_adl {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (i : Nat) (hi1 : 2 ≤ i) (hi3 : i ≤ 3)
    {m mc m3 : Mem} {os : OSState} {sb : BlockId} {soff : Int64} {flush : BitVec IntKind.i32.bits}
    {st : BlockId} {lf : Int} {dw : DeflateWitness} (hc : DMGzCtx prog gEnv m0 os0 m mc m3 os sb soff flush st lf dw)
    {mm m9 : Mem} (hi : DMGzIfOutN prog gEnv m0 os0 m3 mm os sb soff flush dw lf i)
    (ha : DMGzAdlerSet prog gEnv m0 os0 mm m9 os sb soff dw) :
    DMGzIfOutN prog gEnv m0 os0 m3 m9 os sb soff flush dw lf i ∧
    m9.blocks dw.stBid = mm.blocks dw.stBid := by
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
  obtain ⟨⟨m7, hro, hmut1⟩, hadl9, hinv9, hlib9⟩ := ha
  have hltm : ∀ b, (mm.blocks b).isSome = true → b < mm.nextBlock := fun b hb' => by
    cases hm : mm.blocks b with
    | none => simp [hm] at hb'
    | some _ => exact lt_nextBlock_of_some hm
  have h71 : ∀ b, (mm.blocks b).isSome = true → m7.blocks b = mm.blocks b := fun b hb' => hro.2.1 b (hltm b hb')
  have h9m : ∀ b, b ≠ sb → (mm.blocks b).isSome = true → m9.blocks b = mm.blocks b :=
    fun b hb' hs' => (hmut1.2.1 b hb').trans (h71 b hs')
  obtain ⟨st0, hst0, _⟩ := hinvm.owned_heap _ hstO
  have hS9 : m9.blocks dw.stBid = mm.blocks dw.stBid := h9m _ (Ne.symm hsbst) (by simp [hst0])
  have hTs : ∀ fld, readField? prog.tags m9 (.ptr dw.stBid 0) "internal_state" fld =
      readField? prog.tags mm (.ptr dw.stBid 0) "internal_state" fld := fun _ => readField?_congr_block _ hS9
  have hsb7 : m7.blocks sb = some sblk := (h71 sb (by simp [hsblk])).trans hsblk
  have hZ : ∀ fld, fld ≠ "adler" → readField? prog.tags m9 (.ptr sb soff) "z_stream_s" fld =
      readField? prog.tags mm (.ptr sb soff) "z_stream_s" fld :=
    fun fld hf => (dmg_zs_rf h hmut1 hsb7 hsbne hs0 hs1 fld hf).trans (readField?_congr_block _ (h71 sb (by simp [hsblk])))
  have hst09 := dmg_step_adl h hinvm Fsbo hsblk hsbp hsbne hs0 hs1 hro hmut1 hlib9 hinv9 hadl9 hslm s_nom s_aom
  have hpost := dmt_compose (-2) hmid.1 hinv3 Fwr3 Fin3 hst09 (by
    intro aI aI' aO aO'' wrap0 hd0 _ _ _ _ _ h6'
    have hnn' : hd0 ≠ .null := fun hn => by rw [hn, hgz3] at h6'; injection h6' with e; exact hnn e
    exact ⟨fun _ => by decide, fun _ _ _ _ _ hr => absurd hr (by decide), fun hn => absurd hn hnn',
      fun hn => absurd hn hnn'⟩)
  have hhd9 : m9.blocks dw.headBid = mm.blocks dw.headBid := by
    obtain ⟨hdb, hdbS, _⟩ := hinvm.owned_heap _ hhdO
    exact h9m _ (fun e => Fsbo (e ▸ hhdO)) (by simp [hdbS])
  have hxB : DMExtra prog gEnv m0 m9 [.ptr sb soff, .int .i32 flush] := by
    refine dmg_extra_tr hxm hinvm hinv9 (fun fld _ => hTs fld) (fun z hz => ?_) hhd9
      (fun _ => (hTs _).trans hi.2.2.2.2.2)
    unfold readIntField? at hz; rw [hTs] at hz
    obtain ⟨sv, hsv⟩ : ∃ sv, readIntField? prog.tags mm (.ptr dw.stBid 0) "internal_state" "status" = some sv :=
      ⟨_, hsm⟩
    exact hinvm.2.1.1 _ z hsm (by unfold readIntField?; exact hz)
      (by rcases (show i = 2 ∨ i = 3 by omega) with rfl | rfl <;> decide)
  have hlf9 : readIntField? prog.tags m9 (.ptr dw.stBid 0) "internal_state" "last_flush" = some flush.toInt := by
    have := hmid.2.2.2.2.1
    unfold readIntField? at this ⊢; rw [hTs]; exact this
  have hs9 : readIntField? prog.tags m9 (.ptr dw.stBid 0) "internal_state" "status" = some (dmgK i) := by
    unfold readIntField? at hsm ⊢; rw [hTs]; exact hsm
  refine ⟨⟨⟨hpost, fun sb2 soff2 dw2 fl aI0 aI9 aO0 aO9 ha' hi' hg _ _ _ _ _ _ _ _ => ?_, hinv9, hxB, hlf9,
      hmid.2.2.2.2.2.1, fun h6' => ?_, hmid.2.2.2.2.2.2.2.1, fun _ => dmt_symRest0 hinv3 (by dmg_sym0), fun he => hst09.errno (hmid.errno he)⟩, hs9,
      dmg_hdrNB_tr hi.2.2.1 (hTs _) (hZ _ (by decide)) (by unfold readNatField?; rw [hZ _ (by decide)])
        (fun owned' b hown' hnb hbs hsm' => h9m b hbs hsm'),
      fun hg _ _ _ _ _ _ _ => (by rw [hgz3] at hg; injection hg with e; exact absurd e hnn),
      by unfold readNatField?; rw [hTs]; exact hi.2.2.2.2.1, (hTs _).trans hi.2.2.2.2.2⟩, hS9⟩
  · obtain ⟨rfl, rfl, rfl⟩ := dm_args_inj ha'
    have e := deflateStateInv_unique_de hinv3 hi'; subst e
    rw [hgz3] at hg; injection hg with e; exact absurd e hnn
  · rw [hs9] at h6'; injection h6' with e
    rcases (show i = 2 ∨ i = 3 by omega) with rfl | rfl <;> exact absurd e (by decide)

end Zlib.Proof.DeflateMainGz

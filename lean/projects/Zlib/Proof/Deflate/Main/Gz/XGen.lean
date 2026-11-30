import Zlib.Proof.Deflate.Main.Gz.Cpy

/-!
# `deflate()` EXTRA — the NAME/COMMENT step lemmas generalized to block 1 and to the `left`/`beg` loop
state (`Zlib.Proof.DeflateMainGzXGen`)
-/

namespace Zlib.Proof.DeflateMainGz

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate Zlib.Proof Zlib.Proof.DeflateMainTrl

set_option maxRecDepth 200000
set_option maxHeartbeats 3200000
set_option linter.unusedSimpArgs false

local macro "vc_steps" : tactic => `(tactic| (
  vc_unfold_to_loop
  try simp only [forall_eq, eq_self, true_and, and_true]
  vc_unfold_to_loop
  try simp only [forall_eq, eq_self, true_and, and_true]))

theorem dmg_ifoutN_adl1 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (i : Nat) (hi1 : 1 ≤ i) (hi3 : i ≤ 3)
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
    rcases (show i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl | rfl | rfl <;> decide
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
      (by rcases (show i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl | rfl | rfl <;> decide)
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
    rcases (show i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl | rfl | rfl <;> exact absurd e (by decide)


theorem dmg_ifoutN_gzi1 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (i : Nat) (hi1 : 1 ≤ i) (hi3 : i ≤ 3)
    {m mc m3 : Mem} {os : OSState} {sb : BlockId} {soff : Int64} {flush : BitVec IntKind.i32.bits}
    {st : BlockId} {lf : Int} {dw : DeflateWitness} (hc : DMGzCtx prog gEnv m0 os0 m mc m3 os sb soff flush st lf dw)
    {mm m9 : Mem} (hi : DMGzIfOutN prog gEnv m0 os0 m3 mm os sb soff flush dw lf i)
    (hm9 : MemMutRange mm m9 dw.stBid 64 72)
    (hr9 : readField? prog.tags m9 (.ptr dw.stBid 0) "internal_state" "gzindex" = some (.int .u64 0)) :
    DMGzIfOutN prog gEnv m0 os0 m3 m9 os sb soff flush dw lf i ∧
    readNatField? prog.tags m9 (.ptr dw.stBid 0) "internal_state" "gzindex" = some 0 := by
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
    rcases (show i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl | rfl | rfl <;> decide
  have hnn : hd ≠ .null := fun e => by subst e; exact hinvm.2.1.2.1 hgzm _ hsm hkL
  have hgz3 : readField? prog.tags m3 (.ptr dw.stBid 0) "internal_state" "gzhead" = some hd := by
    rw [hgzeq]; exact hgzm
  obtain ⟨st0, hst0, _⟩ := hinvm.owned_heap _ hstO
  have hTs := dmg_gzi_rf h hm9 hst0 Fne
  have hgi9 : readNatField? prog.tags m9 (.ptr dw.stBid 0) "internal_state" "gzindex" = some 0 := by
    unfold readNatField?; rw [hr9]; rfl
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
      (by rcases (show i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl | rfl | rfl <;> decide)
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
    rcases (show i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl | rfl | rfl <;> exact absurd e (by decide)



theorem dmg_ifoutN_bytes1 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (i : Nat) (hi1 : 1 ≤ i) (hi3 : i ≤ 3)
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
    rcases (show i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl | rfl | rfl <;> decide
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
      (by rcases (show i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl | rfl | rfl <;> decide)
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
    rcases (show i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl | rfl | rfl <;> exact absurd e (by decide)




theorem dmg_gzidx_writeX {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (B : DeflateBlockFns prog gEnv m0 os0 userExt) {K : ContPost} {mm : Mem} {os : OSState} {sb : BlockId}
    {soff : Int64} {flush : BitVec IntKind.i32.bits} {lf : Int} {dw : DeflateWitness}
    {suf : LitSuffix} {rad : LitRadix} {sym? : Option String} {lv : Nat} {bg : Nat}
    (hinv : DeflateStateInv prog.tags gEnv mm (.ptr sb soff) dw)
    (hK : ∀ m', MemMutRange mm m' dw.stBid 64 72 →
      readField? prog.tags m' (.ptr dw.stBid 0) "internal_state" "gzindex" = some (.int .u64 0) →
      K.normal (dmSX lv bg sb soff flush dw.stBid lf m' os)) :
    vcStmtGen true prog zlibPointerConfig (deflateMainSpecs h userExt B).toContracts gEnv (.int .i32) K
      (dmSX lv bg sb soff flush dw.stBid lf mm os)
      (.expr (.assign .eq (.arrow (.var "s") "gzindex") (.lit 0 .i32 suf rad sym?))) := by
  have hsa := dmg_structAt h hinv
  dsimp only [dmSX, dmRegs3]
  rw [vcStmtGen_expr_mk]
  apply sh1_vcExprDiscard_assign_arrow hsa
  focus reg_lookup_tac
  focus decide
  focus str_not_mem_tac
  focus rfl
  focus rfl
  focus deflate_schema_field_tac
  focus decide
  rw [vcExprR_lit_mk]
  refine StructAt.vc_write_match_at (fd := ⟨"gzindex", 64, .typedef "ulg" (.int .u64), 8, 8⟩) (fld := "gzindex") hsa
    (by deflate_schema_field_tac) rfl (by decide) (fun _ hp => by cases hp) ?_
  refine vcCast_of_pure (rv := .int .u64 0)
    (by simp [vcPureCast?, CTy.unqual, CTy.isVoid, CTy.intKind?, Sem.ofIntCast, IntKind.signed, valIntNum]) ?_
  refine ⟨⟨_, rfl⟩, fun m' _ hs' hmut' => ?_⟩
  have hm' : MemMutRange mm m' dw.stBid 64 72 := by
    have h0 : (0 : Int64).toInt.toNat = 0 := by decide
    simpa only [h0, Nat.zero_add] using hmut'
  have hrd : readField? prog.tags m' (.ptr dw.stBid 0) "internal_state" "gzindex" = some (.int .u64 0) :=
    structAt_readField?_eq hs' rfl (by deflate_schema_field_tac) (FieldVals.set_self _ _ _)
  first
    | exact hK m' hm' hrd
    | (vc_steps; exact hK m' hm' hrd)


theorem dmg_hcrcU_vcX {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (B : DeflateBlockFns prog gEnv m0 os0 userExt) {KK : ContPost} {mA : Mem} {os : OSState} {sb : BlockId}
    {soff : Int64} {flush : BitVec IntKind.i32.bits} {lf : Int} {dw : DeflateWitness} {hb : BlockId} {ho : Int64}
    {lv : Nat} {bg p a : Nat}
    (hlib : LibGlobalsOk prog gEnv m0 os0 mA os)
    (hinv : DeflateStateInv prog.tags gEnv mA (.ptr sb soff) dw)
    (htc : TypedCell prog.tags mA (.ptr sb soff) (.structTy "z_stream_s"))
    (hs0 : 0 ≤ soff.toInt) (hs1 : soff.toInt + 112 < 2 ^ 63)
    (hpo : readField? prog.tags mA (.ptr dw.stBid 0) "internal_state" "pending_out" = some (.ptr dw.pbufBid 0))
    (hpd : readNatField? prog.tags mA (.ptr dw.stBid 0) "internal_state" "pending" = some p) (hbg : bg ≤ p)
    (hadl : readNatField? prog.tags mA (.ptr sb soff) "z_stream_s" "adler" = some a)
    (hgz : readField? prog.tags mA (.ptr dw.stBid 0) "internal_state" "gzhead" = some (.ptr hb ho))
    (hbS : hb ≠ dw.stBid) (H : DMGzHF prog mA hb ho)
    (hK : ∀ m6, (m6 = mA ∨ ((∃ m7, ROExt mA m7 ∧
        MemMutRange m7 m6 sb (soff.toInt.toNat + 96) (soff.toInt.toNat + 104)) ∧
        ∃ bv : BitVec 64, readField? prog.tags m6 (.ptr sb soff) "z_stream_s" "adler" = some (.int .u64 bv))) →
      KK.normal (dmSX lv bg sb soff flush dw.stBid lf m6 os)) :
    vcStmtGen true prog zlibPointerConfig (deflateMainSpecs h userExt B).toContracts gEnv (.int .i32) KK
      (dmSX lv bg sb soff flush dw.stBid lf mA os) dmgHcrcU := by
  have hok_d := internalStateLayoutOK_of_init h
  have hok_h := gzHeaderLayoutOK_of_init h
  have hsa := dmg_structAt h hinv
  have hsaG := hsa.withField (fld := "gzhead") (by deflate_schema_field_tac)
      (readVal_of_readField?_schema hok_d rfl (by deflate_schema_field_tac) hgz)
  have F2 := hok_h.fieldLayoutSome ⟨"hcrc", 68, .int .i32, 4, 4⟩ (StructSchema.field?_mem (fld := "hcrc") (by rfl)).1
  dsimp only at F2
  have M0 : ∀ p ∈ ([] : List (BlockId × Int64 × Nat)), p = (dw.stBid, Int64.ofInt 40, 8) := fun _ hp => by cases hp
  have hbk2 : ∃ blk, mA.blocks hb = some blk := by
    have := H.blk
    cases e : mA.blocks hb with
    | none => rw [e] at this; cases this
    | some blk => exact ⟨blk, rfl⟩
  unfold dmgHcrcU
  dsimp only [dmSX, dmRegs3]
  rw [vcStmtGen_doWhileLoop_mk]
  dsimp only [↓reduceIte, dmgTrivLoop]
  refine ⟨rfl, fun n s1 hs1 => ?_⟩
  subst hs1
  vc_steps
  obtain ⟨c, hhc⟩ := H.hcrc
  refine dmg_hfld M0 hsaG (by reg_lookup_tac) (by vc_field_vals_tac) hbS hbk2 F2 (Or.inl ⟨_, rfl⟩) hhc ?_
  have rP := dm_rf_u64 hok_d rfl (by deflate_schema_field_tac) rfl hpd
  refine dmg_vcbr (k := .i32) (fun hc0 => ?_) (fun hc0 => ?_)
  rotate_left
  · refine ⟨fun h0 => absurd h0 (by decide), fun _ => ?_⟩
    vc_steps
    refine dmg_vcbr (k := .i32) (fun h0 => absurd h0 (by decide)) (fun _ => ?_)
    simpa [SymState.exitBlock, dmSX, dmRegs3] using hK mA (Or.inl rfl)
  vc_steps
  apply vcExprR_arrow_readField?_schema (x := "s") (stTag := "internal_state") (fld := "pending") (b := dw.stBid)
    (off := 0) (pty := (CTy.typedef "deflate_state" (CTy.structTy "internal_state")).ptr)
    (sty := CTy.typedef "deflate_state" (CTy.structTy "internal_state")) (mv := []) hok_d rfl
  · exact rP
  vc_steps
  rcases hinv.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1 with ⟨lb, pbs, po1, pd1, sn, se, ol, sl, mt, bb_, bvx, bu, pblk,
      r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14,
      k1, k2, k3, k4, k5, k6, k7, k8, k9, k10, k11, k12, pb1, pb2, pb3, pb4, pb5, pb6, pb7⟩
  have hpd1 : pd1 = p := Option.some.inj (r5.symm.trans hpd)
  subst hpd1
  have hplt : pd1 < 2 ^ 64 := by omega
  refine ⟨fun hc => Val.noConfusion hc, dmg_gt_u64 hplt (by omega) ?_⟩
  by_cases hlt : bg < pd1
  · simp only [hlt, ↓reduceIte]
    refine dmg_vcbr (k := .i32) (fun _ => ?_) (fun h0 => absurd (by decide) h0)
    refine ⟨fun _ => ?_, fun h0 => absurd (by decide) h0⟩
    vc_steps
    have hok_z := zStreamLayoutOK_of_init h
    have hsS := typedCell_to_structAt_zStream h htc
    have rA := dm_rf_u64 hok_z rfl (by deflate_schema_field_tac) rfl hadl
    have hsSA := hsS.withField (fld := "adler") (by deflate_schema_field_tac)
        (readVal_of_readField?_schema hok_z rfl (by deflate_schema_field_tac) rA)
    have rPd := dm_rf_u64 hok_d rfl (by deflate_schema_field_tac) rfl hpd
    have hsaP := (hsa.withField (fld := "pending_buf") (by deflate_schema_field_tac)
        (readVal_of_readField?_schema hok_d rfl (by deflate_schema_field_tac) r3)).withField (fld := "pending")
        (by deflate_schema_field_tac) (readVal_of_readField?_schema hok_d rfl (by deflate_schema_field_tac) rPd)
    apply sh1_vcExprDiscard_assign_arrow hsSA
    focus reg_lookup_tac
    focus decide
    focus str_not_mem_tac
    focus rfl
    focus rfl
    focus deflate_schema_field_tac
    focus decide
    rw [vcExprR_call_mk]
    refine vcExprR_var_fnProto h.base (by reg_lookup_tac) rfl dmg_crcz_not_global dmg_crcz_not_enum
      (Zlib.Proof.prog_fnProtos_crc32_z h.base) ?_
    dsimp only [CTy.unqual]; rw [dmg_ctr_crcz h userExt B]; dsimp only [CallSpec.toCallContract]
    refine ⟨rfl, rfl, rfl, rfl, ?_⟩
    unfold vcCallArgs
    refine sh1_vcExprR_arrow (fd := ⟨"adler", 96, .typedef "uLong" (.int .u64), 8, 8⟩)
      (sty := CTy.typedef "z_stream" (CTy.structTy "z_stream_s")) hsSA (by reg_lookup_tac)
      (by decide) (by decide) rfl rfl (by deflate_schema_field_tac) (by decide) (fun _ hp => by cases hp)
      (by vc_field_vals_tac) ?_
    unfold vcCallArgs
    vc_steps
    refine sh1_vcExprR_arrow (fd := ⟨"pending_buf", 16, .ptr (.typedef "Bytef" (.typedef "Byte" (.int .u8))), 8, 8⟩)
      (sty := CTy.typedef "deflate_state" (CTy.structTy "internal_state")) hsaP (by reg_lookup_tac) (by decide)
      (by decide) rfl rfl (by deflate_schema_field_tac) (by decide)
      (fun _ hp => by cases hp) (by vc_field_vals_tac) ?_
    vc_steps
    refine ⟨fun hc => Val.noConfusion hc, dmg_ptr_add_u64 (by omega) pb1 (by omega) ?_⟩
    vc_steps
    refine sh1_vcExprR_arrow (fd := ⟨"pending", 40, .typedef "ulg" (.int .u64), 8, 8⟩)
      (sty := CTy.typedef "deflate_state" (CTy.structTy "internal_state")) hsaP (by reg_lookup_tac) (by decide)
      (by decide) rfl rfl (by deflate_schema_field_tac) (by decide)
      (fun _ hp => by cases hp) (by vc_field_vals_tac) ?_
    vc_steps
    refine ⟨fun hc => Val.noConfusion hc, dmg_sub_u64 hplt (by omega) rfl rfl (fun r hr => ?_)⟩
    try dsimp only [List.nil_append, List.cons_append, CTy.decay, symState_mem_mk, symState_os_mk]
    have hco : Sem.coerceCallArgs mA (dmCrc32zProtoCallSpec (ext := zlibExt userExt) h.base).paramTys
        (dmCrc32zProtoCallSpec (ext := zlibExt userExt) h.base).variadic
        [(Val.int IntKind.u64 (BitVec.ofNat 64 a), CTy.int IntKind.u64),
          (Val.ptr dw.pbufBid (Int64.ofInt ↑bg), (CTy.typedef "Bytef" (CTy.typedef "Byte" (CTy.int IntKind.u8))).ptr),
          (Val.int IntKind.u64 r, CTy.int IntKind.u64)] =
        some [.int .u64 (BitVec.ofNat 64 a), .ptr dw.pbufBid (Int64.ofInt ↑bg), .int .u64 r] := by
      simp [dmCrc32zProtoCallSpec, dmCrc32zProtoParamTys, Sem.coerceCallArgs, Sem.castVal, CTy.unqual, CTy.isVoid,
        CTy.intKind?, Sem.ofIntCast, IntKind.signed]
      first
        | (constructor <;> congr 1 <;> apply BitVec.eq_of_toNat_eq <;> simp [BitVec.toNat_ofInt] <;> omega)
        | (congr 1; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_ofInt]; omega)
        | skip
    rw [hco]
    try dsimp only
    have e0 : Int64.ofNat po1 = 0 := by
      rw [r4] at hpo; injection hpo with e; injection e
    have hpo_toInt : (Int64.ofNat po1).toInt = (po1 : Int) := int64_ofNat_toInt_dw (by omega)
    have hpo0 : po1 = 0 := by
      have := hpo_toInt; rw [e0] at this; simp at this; omega
    subst hpo0
    have hbgI : (Int64.ofInt (bg : Int)).toInt = (bg : Int) := int64_ofInt_toInt (by omega) (by omega)
    have hread : Readable mA (.ptr dw.pbufBid (Int64.ofInt ↑bg)) r.toNat := by
      refine ⟨dw.pbufBid, _, pblk, rfl, pb1, inBounds_iff.mpr ⟨by rw [hbgI]; omega, by rw [hbgI]; omega⟩,
        fun i hi => ?_⟩
      rw [hbgI, Int.toNat_natCast]
      have := pb6 (bg + i) (by omega)
      simpa [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using this
    obtain ⟨_, _, _, _, _, _, T1, T2, T3⟩ := crc32Pre_of_baseInv (crc := 0) (len := 0) h.base hlib.2.2 (Or.inl rfl)
      (Or.inl rfl)
    refine ⟨⟨_, _, _, rfl, Or.inr ⟨_, _, rfl⟩, Or.inr (Or.inr hread), T1, T2, T3⟩, ?_⟩
    rintro rv_cr m7 os7 ⟨rfl, hro7, bv_cr, rfl⟩
    have hsb7 : m7.blocks sb = mA.blocks sb := by
      rcases htc with ⟨b, o, blk, hp, hb, _⟩; cases hp
      exact hro7.2.1 _ (lt_nextBlock_of_some hb)
    have hsS7 := hsS.of_blocks_eq hsb7
    refine StructAt.vc_write_match_at (fd := ⟨"adler", 96, .typedef "uLong" (.int .u64), 8, 8⟩) (fld := "adler") hsS7
      (by deflate_schema_field_tac) rfl (by decide) (fun _ hp => by cases hp) ?_
    refine vcCast_of_pure (vcPureCast_uLong_self bv_cr) ?_
    refine ⟨⟨_, rfl⟩, fun m1 _ hs1' hmut1 => ?_⟩
    have hO : (Int64.ofInt (soff.toInt + ((96 : Nat) : Int))).toInt = soff.toInt + 96 :=
      int64_ofInt_toInt (by omega) (by omega)
    have hm1 : MemMutRange m7 m1 sb (soff.toInt.toNat + 96) (soff.toInt.toNat + 104) := by
      have e1 : (Int64.ofInt (soff.toInt + ((96 : Nat) : Int))).toInt.toNat = soff.toInt.toNat + 96 := by
        rw [hO]; omega
      simpa only [e1, Nat.add_assoc] using hmut1
    have hrd1 : readField? prog.tags m1 (.ptr sb soff) "z_stream_s" "adler" = some (.int .u64 bv_cr) :=
      structAt_readField?_eq hs1' rfl (by deflate_schema_field_tac) (FieldVals.set_self _ _ _)
    vc_steps
    refine dmg_vcbr (k := .i32) (fun h0 => absurd h0 (by decide)) (fun _ => ?_)
    simpa [SymState.exitBlock, dmSX, dmRegs3] using hK m1 (Or.inr ⟨⟨m7, hro7, hm1⟩, bv_cr, hrd1⟩)
  · simp only [hlt, ↓reduceIte]
    refine dmg_vcbr (k := .i32) (fun h0 => absurd h0 (by decide)) (fun _ => ?_)
    refine ⟨fun h0 => absurd h0 (by decide), fun _ => ?_⟩
    vc_steps
    refine dmg_vcbr (k := .i32) (fun h0 => absurd h0 (by decide)) (fun _ => ?_)
    simpa [SymState.exitBlock, dmSX, dmRegs3] using hK mA (Or.inl rfl)


theorem dmg_hcrcU_stepX {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (B : DeflateBlockFns prog gEnv m0 os0 userExt) (i : Nat) (hi1 : 1 ≤ i) (hi3 : i ≤ 3)
    {m mc m3 : Mem} {os : OSState} {sb : BlockId} {soff : Int64} {flush : BitVec IntKind.i32.bits}
    {st : BlockId} {lf : Int} {dw : DeflateWitness} (hc : DMGzCtx prog gEnv m0 os0 m mc m3 os sb soff flush st lf dw)
    {KK : ContPost} {lv : Nat} {bg : Nat} {mm : Mem}
    (hi : DMGzIfOutN prog gEnv m0 os0 m3 mm os sb soff flush dw lf i)
    (hbg : ∃ p, readNatField? prog.tags mm (.ptr dw.stBid 0) "internal_state" "pending" = some p ∧ bg ≤ p)
    (hK : ∀ mB, DMGzIfOutN prog gEnv m0 os0 m3 mB os sb soff flush dw lf i →
      readField? prog.tags mB (.ptr dw.stBid 0) "internal_state" "gzindex" =
        readField? prog.tags mm (.ptr dw.stBid 0) "internal_state" "gzindex" →
      (∀ b, b ≠ sb → (mm.blocks b).isSome = true → mB.blocks b = mm.blocks b) →
      KK.normal (dmSX lv bg sb soff flush dw.stBid lf mB os)) :
    vcStmtGen true prog zlibPointerConfig (deflateMainSpecs h userExt B).toContracts gEnv (.int .i32) KK
      (dmSX lv bg sb soff flush dw.stBid lf mm os) dmgHcrcU := by
  have hc0 := hc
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
  have hok_h := gzHeaderLayoutOK_of_init h
  obtain ⟨owned, hd, _, _, hown, hgzm, hready, _, _, _⟩ := id hi.2.2.1
  have hkL : dmgK i ∈ ([69, 73, 91, 103] : List Int) := by
    rcases (show i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl | rfl | rfl <;> decide
  obtain ⟨hb, ho, rfl⟩ : ∃ hb ho, hd = .ptr hb ho := by
    rcases hready with h0 | ⟨htc, _⟩
    · subst h0; exact absurd (hinvm.2.1.2.1 hgzm _ hsm) (fun hn => hn hkL)
    · rcases htc with ⟨b, o, _, hp, _⟩; exact ⟨b, o, hp⟩
  have hdj : DisjointFrom (.ptr hb ho) owned := by
    rcases hready with h0 | ⟨_, hdj, _⟩
    · cases h0
    · exact hdj
  have hbS : hb ≠ dw.stBid := fun e => hdj hb rfl (hown _ (e ▸ hstO))
  have H := dmg_hf_of_ready hok_h hready
  obtain ⟨p, hp, hbgp⟩ := hbg
  obtain ⟨a, ha⟩ : ∃ a, readNatField? prog.tags mm (.ptr sb soff) "z_stream_s" "adler" = some a := by
    have had := hinvm.1.2.2.2.2.2.2.1
    first | exact had | exact ⟨_, had⟩
  refine dmg_hcrcU_vcX h userExt B hlibm hinvm Ftc hs0 hs1 hi.2.2.2.2.2 hp hbgp ha hgzm hbS H (fun m6 h6 => ?_)
  rcases h6 with rfl | ⟨⟨m7', hro', hmut'⟩, bv', hrd'⟩
  · exact hK _ hi rfl (fun _ _ _ => rfl)
  · obtain ⟨i6, l6, a6⟩ := dmg_adler_facts h hinvm hlibm Fsbo hsblk hsbne hm0sb hs0 hs1 hro' hmut' hrd'
    obtain ⟨hoN, hS⟩ := dmg_ifoutN_adl1 h i hi1 hi3 hc0 hi ⟨⟨m7', hro', hmut'⟩, a6, i6, l6⟩
    refine hK m6 hoN (readField?_congr_block _ hS) (fun b hb hs' => ?_)
    have hlt : b < mm.nextBlock := by
      cases e : mm.blocks b with
      | none => rw [e] at hs'; cases hs'
      | some _ => exact lt_nextBlock_of_some e
    exact (hmut'.2.1 b hb).trans (hro'.2.1 b hlt)


end Zlib.Proof.DeflateMainGz

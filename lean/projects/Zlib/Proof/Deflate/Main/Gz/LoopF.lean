import Zlib.Proof.Deflate.Main.Gz.LoopE

/-!
# `deflate()` COMMENT — the loop tail `HCRC_UPDATE(beg)` (`Zlib.Proof.DeflateMainGzLoopF`): `DMGzLoopFin 3` proved
-/

namespace Zlib.Proof.DeflateMainGz

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate Zlib.Proof Zlib.Proof.DeflateMainTrl

set_option maxRecDepth 200000
set_option maxHeartbeats 3200000
set_option linter.unusedSimpArgs false

/-- The `HCRC_UPDATE(beg)` step from the loop-exit facts, keeping `DMGzIfOutN`. -/
theorem dmg_hcrcU_step {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (B : DeflateBlockFns prog gEnv m0 os0 userExt) (i : Nat) (hi1 : 2 ≤ i) (hi3 : i ≤ 3)
    {m mc m3 : Mem} {os : OSState} {sb : BlockId} {soff : Int64} {flush : BitVec IntKind.i32.bits}
    {st : BlockId} {lf : Int} {dw : DeflateWitness} (hc : DMGzCtx prog gEnv m0 os0 m mc m3 os sb soff flush st lf dw)
    {KK : ContPost} {vv : Val} {bg : Nat} {mm : Mem}
    (hi : DMGzIfOutN prog gEnv m0 os0 m3 mm os sb soff flush dw lf i)
    (hbg : ∃ p, readNatField? prog.tags mm (.ptr dw.stBid 0) "internal_state" "pending" = some p ∧ bg ≤ p)
    (hK : ∀ mB, DMGzIfOutN prog gEnv m0 os0 m3 mB os sb soff flush dw lf i →
      readField? prog.tags mB (.ptr dw.stBid 0) "internal_state" "gzindex" =
        readField? prog.tags mm (.ptr dw.stBid 0) "internal_state" "gzindex" →
      (∀ b, b ≠ sb → (mm.blocks b).isSome = true → mB.blocks b = mm.blocks b) →
      KK.normal (dmSV vv bg sb soff flush dw.stBid lf mB os)) :
    vcStmtGen true prog zlibPointerConfig (deflateMainSpecs h userExt B).toContracts gEnv (.int .i32) KK
      (dmSV vv bg sb soff flush dw.stBid lf mm os) dmgHcrcU := by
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
    rcases (show i = 2 ∨ i = 3 by omega) with rfl | rfl <;> decide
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
  refine dmg_hcrcU_vc h userExt B hlibm hinvm Ftc hs0 hs1 hi.2.2.2.2.2 hp hbgp ha hgzm hbS H (fun m6 h6 => ?_)
  rcases h6 with rfl | ⟨⟨m7', hro', hmut'⟩, bv', hrd'⟩
  · exact hK _ hi rfl (fun _ _ _ => rfl)
  · obtain ⟨i6, l6, a6⟩ := dmg_adler_facts h hinvm hlibm Fsbo hsblk hsbne hm0sb hs0 hs1 hro' hmut' hrd'
    obtain ⟨hoN, hS⟩ := dmg_ifoutN_adl h i hi1 hi3 hc0 hi ⟨⟨m7', hro', hmut'⟩, a6, i6, l6⟩
    refine hK m6 hoN (readField?_congr_block _ hS) (fun b hb hs' => ?_)
    have hlt : b < mm.nextBlock := by
      cases e : mm.blocks b with
      | none => rw [e] at hs'; cases hs'
      | some _ => exact lt_nextBlock_of_some e
    exact (hmut'.2.1 b hb).trans (hro'.2.1 b hlt)

theorem dmGzLoopFin3_of {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (B : DeflateBlockFns prog gEnv m0 os0 userExt) : DMGzLoopFin h userExt B 3 [dmgHcrcU] := by
  intro m mc m3 os sb soff flush st lf dw hc x bg mA hq
  rw [vcStmtListGen_singleton_mk]
  exact dmg_hcrcU_step h userExt B 3 (by decide) (by decide) hc hq.1 hq.2
    (fun mB hoN _ _ => ⟨mB, ⟨hoN, fun h3 => absurd h3 (by decide)⟩, rfl⟩)

end Zlib.Proof.DeflateMainGz

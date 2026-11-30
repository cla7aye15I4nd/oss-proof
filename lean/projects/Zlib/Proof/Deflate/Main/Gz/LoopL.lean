import Zlib.Proof.Deflate.Main.Gz.LoopK

/-!
# `deflate()` NAME / COMMENT — `DMGzRdPut` proved (`Zlib.Proof.DeflateMainGzLoopL`)
-/

namespace Zlib.Proof.DeflateMainGz

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate Zlib.Proof Zlib.Proof.DeflateMainTrl

set_option maxRecDepth 200000
set_option maxHeartbeats 3200000
set_option linter.unusedSimpArgs false

theorem dmGzRdPut_of {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (B : DeflateBlockFns prog gEnv m0 os0 userExt) (i : Nat) (hi1 : 2 ≤ i) (hi3 : i ≤ 3) :
    DMGzRdPut h userExt B i := by
  intro m mc m3 os sb soff flush st lf dw hc vv bg mB hq hpp
  have hc0 := hc
  obtain ⟨hpre, _, _, _, hmu, hlibc, _, _, hao, _, hmut, _, hdw, hinv, hinv3⟩ := hc
  subst hdw
  have hok_h := gzHeaderLayoutOK_of_init h
  obtain ⟨hoN, ⟨hb, ho, fb, fo, len, hgz, hfp, hlen⟩, ⟨g, hg, hgl⟩, ⟨p, hp, hbgp⟩⟩ := hq
  obtain ⟨p', ps, hp', hps, hplt⟩ := hpp
  have ep : p' = p := Option.some.inj (hp'.symm.trans hp)
  subst p'
  have hmid := hoN.1
  obtain ⟨_, _, _, _, _, _, _, Fsbo, _, Fne⟩ := dmt_ctx hpre hao hmu hlibc hmut hinv hinv3 hmid
  have hinvB := hmid.2.2.1
  have hlen' : dmgLen prog.tags i mB dw.stBid = len := by simp [dmgLen, hgz, hfp, hlen]
  rw [hlen'] at hgl
  have hstO : dw.stBid ∈ dw.ownedList := by simp [DeflateWitness.ownedList]
  have hpbO : dw.pbufBid ∈ dw.ownedList := by simp [DeflateWitness.ownedList]
  obtain ⟨owned, hd, _, _, hown, hgzm, hready, _, _, _⟩ := id hoN.2.2.1
  rw [hgz] at hgzm; injection hgzm with e; subst e
  have hdj : DisjointFrom (.ptr hb ho) owned := by
    rcases hready with h0 | ⟨_, hdj, _⟩
    · cases h0
    · exact hdj
  have hbS : hb ≠ dw.stBid := fun e => hdj hb rfl (hown _ (e ▸ hstO))
  have hbP : hb ≠ dw.pbufBid := fun e => hdj hb rfl (hown _ (e ▸ hpbO))
  have hfdj : DisjointFrom (.ptr fb fo) owned := by
    rcases (show i = 2 ∨ i = 3 by omega) with rfl | rfl
    · rcases hready with h0 | ⟨_, _, _, _, _, _, _, ⟨np, hnp, _, hnpd⟩, _⟩
      · cases h0
      rw [show dmgFld 2 = "name" from rfl] at hfp; rw [hfp] at hnp; injection hnp with e; subst e; exact hnpd
    · rcases hready with h0 | ⟨_, _, _, _, _, _, _, _, ⟨cp, hcp, _, hcpd⟩⟩
      · cases h0
      rw [show dmgFld 3 = "comment" from rfl] at hfp; rw [hfp] at hcp; injection hcp with e; subst e; exact hcpd
  have hfbS : fb ≠ dw.stBid := fun e => hfdj fb rfl (hown _ (e ▸ hstO))
  have hfbP : fb ≠ dw.pbufBid := fun e => hfdj fb rfl (hown _ (e ▸ hpbO))
  have H := dmg_hf_of_ready hok_h hready
  have hbk : ∃ blk, mB.blocks hb = some blk := by
    have := H.blk
    cases e : mB.blocks hb with
    | none => rw [e] at this; cases this
    | some blk => exact ⟨blk, rfl⟩
  have F : fieldLayout? prog.tags (.structTy "gz_header_s") (dmgFld i) =
      some (dmgFOff i, .ptr (.typedef "Bytef" (.typedef "Byte" (.int .u8)))) := by
    rcases (show i = 2 ∨ i = 3 by omega) with rfl | rfl
    · exact hok_h.fieldLayoutSome ⟨"name", 40, .ptr (.typedef "Bytef" (.typedef "Byte" (.int .u8))), 8, 8⟩
        (StructSchema.field?_mem (fld := "name") (by rfl)).1
    · exact hok_h.fieldLayoutSome ⟨"comment", 56, .ptr (.typedef "Bytef" (.typedef "Byte" (.int .u8))), 8, 8⟩
        (StructSchema.field?_mem (fld := "comment") (by rfl)).1
  obtain ⟨blkF, hbF, _, hFlt, _⟩ := strlenAt_spec hlen
  have hgb : g + 1 < 2 ^ 64 := by have := blkF.sizeLt; rw [ptrDiffLimit_val] at this; omega
  obtain ⟨st0, hst0, _⟩ := hinvB.owned_heap _ hstO
  obtain ⟨bv, hbvm, hbv8⟩ := dmg_bv8 h hmid.2.2.2.1 hinvB
  rw [vcStmtListGen_cons_mk]
  refine dmg_rd_vc (mB := mB) (vv := vv) (bg := bg) h userExt B F hinvB hgz hbS hbk hfp hfbS hlen hg hgl (fun m' x hm' hrd' hiff => ?_)
  obtain ⟨hoN', hgi'⟩ := dmg_ifoutN_gziV h i hi1 hi3 hc0 hoN hm' hgb hrd'
  have hTg := dmg_gzi_rf h hm' hst0 Fne
  have rN : ∀ fld, fld ≠ "gzindex" → readNatField? prog.tags m' (.ptr dw.stBid 0) "internal_state" fld =
      readNatField? prog.tags mB (.ptr dw.stBid 0) "internal_state" fld :=
    fun fld hf => by unfold readNatField?; rw [hTg fld hf]
  dsimp only
  dsimp only [dmSV]
  rw [vcStmtListGen_singleton_mk]
  refine dmg_put_vc (m2 := m') (x := x) (bg := bg) h userExt B hoN'.1.1.1.2.1 hoN'.1.2.2.1 Fsbo hoN'.2.2.2.2.2 ((rN _ (by decide)).trans hp)
    ((rN _ (by decide)).trans hps) hplt hoN'.2.2.2.2.1 ((rN _ (by decide)).trans hbvm) hbv8 (fun mC hbo => ?_)
  have hoNC := dmg_ifoutN_bytes h i hi1 hi3 hc0 hoN' hbo
  have hTC : ∀ fld, fld ≠ "pending" → fld ≠ "gzindex" →
      readField? prog.tags mC (.ptr dw.stBid 0) "internal_state" fld =
        readField? prog.tags mB (.ptr dw.stBid 0) "internal_state" fld :=
    fun fld h1 h2 => (hbo.2.2.2.1 fld h1).trans (hTg fld h2)
  have hHB : mC.blocks hb = mB.blocks hb := by
    have e1 : m'.blocks hb = mB.blocks hb := hm'.2.1 hb hbS
    exact (dmg_bo_blk hbo (by rw [e1]; obtain ⟨_, hh⟩ := hbk; simp [hh]) hbS hbP).trans e1
  have hFB : mC.blocks fb = mB.blocks fb := by
    have e1 : m'.blocks fb = mB.blocks fb := hm'.2.1 fb hfbS
    exact (dmg_bo_blk hbo (by rw [e1, hbF]; rfl) hfbS hfbP).trans e1
  have hgzC : readField? prog.tags mC (.ptr dw.stBid 0) "internal_state" "gzhead" = some (.ptr hb ho) :=
    (hTC _ (by decide) (by decide)).trans hgz
  have hfpC : readField? prog.tags mC (.ptr hb ho) "gz_header_s" (dmgFld i) = some (.ptr fb fo) :=
    (readField?_congr_block _ hHB).trans hfp
  have hlenC : mC.strlenAt fb fo = some len := strlenAt_congr_block hFB hlen
  have hgiC : readNatField? prog.tags mC (.ptr dw.stBid 0) "internal_state" "gzindex" = some (g + 1) := by
    unfold readNatField? at hgi' ⊢; rw [hbo.2.2.2.1 _ (by decide)]; exact hgi'
  have hpC : readNatField? prog.tags mC (.ptr dw.stBid 0) "internal_state" "pending" = some (p + 1) :=
    hbo.2.2.1 p ((rN _ (by decide)).trans hp)
  have hpsC : readNatField? prog.tags mC (.ptr dw.stBid 0) "internal_state" "pending_buf_size" = some ps := by
    unfold readNatField? at hps ⊢; rw [hTC _ (by decide) (by decide)]; exact hps
  have hlenC' : dmgLen prog.tags i mC dw.stBid = len := by simp [dmgLen, hgzC, hfpC, hlenC]
  refine ⟨x, bg, mC, rfl, fun hx => ⟨⟨hoNC, ⟨hb, ho, fb, fo, len, hgzC, hfpC, hlenC⟩,
    ⟨g + 1, hgiC, by rw [hlenC']; have := (not_congr hiff).mp hx; omega⟩, ⟨p + 1, hpC, by omega⟩⟩, ?_⟩,
    fun _ => ⟨hoNC, ⟨p + 1, hpC, by omega⟩⟩⟩
  have hne : g ≠ len := (not_congr hiff).mp hx
  simp only [dmgMeasV, dmSV, hlenC', hlen', hgiC, hg, hpC, hp, hpsC, hps, Option.getD_some]
  split <;> split <;> omega

end Zlib.Proof.DeflateMainGz

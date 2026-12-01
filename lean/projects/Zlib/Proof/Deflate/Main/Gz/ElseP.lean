import Zlib.Proof.Deflate.Main.Gz.ElseH

/-!
# `deflate()` GZIP_STATE with a header — the statement sequence (`Zlib.Proof.DeflateMainGzElseP`)

`dmGzNullElse_of`: `DMGzNullElse` from `DMGzElseFin` (the pure part: `DMGzInv` after `status = EXTRA_STATE`).
-/

namespace Zlib.Proof.DeflateMainGz

open C99 Machine C99.Sem C99.Proof VCGen Zlib.Spec Zlib.Deflate Zlib.Proof Zlib.Proof.DeflateMainTrl

set_option maxRecDepth 200000
set_option maxHeartbeats 3200000
set_option linter.unusedSimpArgs false

theorem dmg_rv_int_td {tags : TypeEnv} {m : Mem} {b : BlockId} {off : Int64} {k : IntKind} {nm : String} {v : Val}
    (h : Sem.readVal tags m b off (.typedef nm (.int k)) = some v) : ∃ bv, v = .int k bv := by
  unfold Sem.readVal at h
  dsimp only [CTy.unqual, CTy.intKind?, bind, Option.bind, guard, pure, Pure.pure, failure,
    Alternative.failure] at h
  cases hm : m.blocks b with
  | none => rw [hm] at h; cases h
  | some blk =>
    rw [hm] at h; dsimp only at h
    by_cases ha : Mem.isAligned blk off k.align = true
    · rw [ite_eq_left_iff.mpr (fun h => absurd ha h)] at h; dsimp only at h
      cases hrb : m.readBytes b off k.bytes with
      | none => rw [hrb] at h; cases h
      | some bs =>
        rw [hrb] at h; dsimp only at h
        cases hdec : Mem.decodeInt k bs with
        | none => rw [hdec] at h; cases h
        | some bv => rw [hdec] at h; dsimp only at h; injection h with hval; exact ⟨bv, hval.symm⟩
    · rw [ite_eq_right_iff.mpr (fun h => absurd h ha)] at h; cases h

theorem dmg_hf_of_ready {prog : Prog} {owned : BlockSet} {m : Mem} {hb : BlockId} {ho : Int64}
    (hok : StructLayoutOK prog.tags gzHeaderSchema)
    (hr : DeflateHeaderReady prog.tags owned m (.ptr hb ho)) : DMGzHF prog m hb ho := by
  rcases hr with h0 | ⟨htc, _, ⟨tv, htv⟩, ⟨tmv, htm⟩, ⟨osv, hosv⟩, ⟨hcv, hhc⟩, ⟨ep, elen, hep, hel, hepr⟩,
    ⟨np, hnp, hnpc, _⟩, ⟨cp, hcp, hcpc, _⟩⟩
  · cases h0
  have F1 := hok.fieldLayoutSome ⟨"text", 0, .int .i32, 4, 4⟩ (StructSchema.field?_mem (fld := "text") (by rfl)).1
  have F2 := hok.fieldLayoutSome ⟨"hcrc", 68, .int .i32, 4, 4⟩ (StructSchema.field?_mem (fld := "hcrc") (by rfl)).1
  have F4 := hok.fieldLayoutSome ⟨"os", 20, .int .i32, 4, 4⟩ (StructSchema.field?_mem (fld := "os") (by rfl)).1
  have F5 : fieldLayout? prog.tags (.structTy "gz_header_s") "time" = some (8, .typedef "uLong" (.int .u64)) :=
    hok.fieldLayoutSome ⟨"time", 8, .typedef "uLong" (.int .u64), 8, 8⟩
    (StructSchema.field?_mem (fld := "time") (by rfl)).1
  dsimp only at F1 F2 F4 F5
  have i1 : ∀ fld n v, fieldLayout? prog.tags (.structTy "gz_header_s") fld = some (n, .int .i32) →
      readField? prog.tags m (.ptr hb ho) "gz_header_s" fld = some v → ∃ bv, v = .int .i32 bv := by
    intro fld n v hf hv; unfold readField? at hv; rw [hf] at hv
    exact Zlib.Proof.DeflateApi.readVal_int_shape (tags := prog.tags) (by simpa [bind, Option.bind] using hv)
  obtain ⟨t, rfl⟩ := i1 _ _ _ F1 htv
  obtain ⟨c, rfl⟩ := i1 _ _ _ F2 hhc
  obtain ⟨o, rfl⟩ := i1 _ _ _ F4 hosv
  obtain ⟨tt, rfl⟩ : ∃ bv, tmv = .int .u64 bv := by
    unfold readField? at htm; rw [F5] at htm
    exact dmg_rv_int_td (tags := prog.tags) (by simpa [bind, Option.bind] using htm)
  refine ⟨?_, ⟨t, htv⟩, ⟨c, hhc⟩, ⟨tt, htm⟩, ⟨o, hosv⟩, ?_, ⟨ep, hep, ?_⟩, ⟨np, hnp, ?_⟩, ⟨cp, hcp, ?_⟩⟩
  · rcases htc with ⟨b, o', blk, hp, hb', _⟩; cases hp; simp [hb']
  · intro hne
    have hepne : ep ≠ .null := fun he => hne (he ▸ hep)
    exact ⟨_, dm_rf_u32 (fd := ⟨"extra_len", 32, .typedef "uInt" (.int .u32), 4, 4⟩) hok rfl (by rfl) rfl (hel hepne)⟩
  · rcases hepr with h0 | ⟨⟨b, o', _, hp, _⟩, _⟩
    · exact Or.inl h0
    · exact Or.inr ⟨b, o', hp⟩
  · rcases hnpc with h0 | ⟨b, o', _, hp, _⟩
    · exact Or.inl h0
    · exact Or.inr ⟨b, o', hp⟩
  · rcases hcpc with h0 | ⟨b, o', _, hp, _⟩
    · exact Or.inl h0
    · exact Or.inr ⟨b, o', hp⟩

/-- Named hypothesis (pure): `DMGzInv` after the header branch of GZIP_STATE. -/
def DMGzElseFin (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) : Prop :=
  ∀ (m mc m3 : Mem) (os : OSState) (sb : BlockId) (soff : Int64) (flush : BitVec IntKind.i32.bits)
    (st : BlockId) (lf : Int) (dw : DeflateWitness),
    DMGzCtx prog gEnv m0 os0 m mc m3 os sb soff flush st lf dw →
    ∀ mm, DMGzInv prog gEnv m0 os0 m3 mm os sb soff flush dw lf →
    readIntField? prog.tags mm (.ptr st 0) "internal_state" "status" = some 57 →
    ∀ m1, DMGzAdlerSet prog gEnv m0 os0 mm m1 os sb soff dw →
    ∀ m2, DMGzBytesOut prog gEnv m0 os0 m1 m2 os sb soff dw 3 →
    ∀ hb ho, readField? prog.tags m2 (.ptr st 0) "internal_state" "gzhead" = some (.ptr hb ho) →
    ∀ m4, DMGzBytesOut prog gEnv m0 os0 m2 m4 os sb soff dw 7 →
    ∀ m5, (m5 = m4 ∨ DMGzBytesOut prog gEnv m0 os0 m4 m5 os sb soff dw 2) →
    ∀ m6, (m6 = m5 ∨ DMGzAdlerSet prog gEnv m0 os0 m5 m6 os sb soff dw) →
    ∀ m8, MemMutRange m6 m8 dw.stBid 64 72 →
    readField? prog.tags m8 (.ptr dw.stBid 0) "internal_state" "gzindex" = some (.int .u64 0) →
    ∀ m9, MemMutRange m8 m9 dw.stBid 8 12 →
    readField? prog.tags m9 (.ptr dw.stBid 0) "internal_state" "status" =
      some (.int .i32 (BitVec.ofInt IntKind.i32.bits 69)) →
    DMGzInv prog gEnv m0 os0 m3 m9 os sb soff flush dw lf ∧ dmgNotIn prog m9 dw (dmgL.take 1)

theorem dmg_bo_blk {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {mA mB : Mem} {os : OSState}
    {sb : BlockId} {soff : Int64} {dw : DeflateWitness} {k : Nat}
    (hb : DMGzBytesOut prog gEnv m0 os0 mA mB os sb soff dw k) {b : BlockId} (hs : (mA.blocks b).isSome = true)
    (h1 : b ≠ dw.stBid) (h2 : b ≠ dw.pbufBid) : mB.blocks b = mA.blocks b :=
  hb.2.2.2.2.1.2.2.1 b hs (touchesBlock_nil _) (by rintro (h | h) <;> contradiction) id

theorem dmGzNullElse_of {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (B : DeflateBlockFns prog gEnv m0 os0 userExt) (hfin : DMGzElseFin prog gEnv m0 os0) :
    DMGzNullElse h userExt B := by
  intro m mc m3 os sb soff flush st lf dw hc mm hi hs m1 ha m2 hbo hb ho hgz2
  have hfin' := hfin m mc m3 os sb soff flush st lf dw hc mm hi hs m1 ha m2 hbo hb ho hgz2
  have hdw : dw.stBid = st := hc.2.2.2.2.2.2.2.2.2.2.2.2.1
  subst hdw
  obtain ⟨hpre, _, _, _, hmu, hlibc, _, _, hao, _, hmut, _, _, hinv, hinv3⟩ := hc
  have hok_h := gzHeaderLayoutOK_of_init h
  have hmid := hi.1
  obtain ⟨_, _, Ftc, ⟨sblk, hsblk, hsbp⟩, _, _, _, Fsbo, _, Fne⟩ := dmt_ctx hpre hao hmu hlibc hmut hinv hinv3 hmid
  have hinvm := hmid.2.2.1
  have hxm := hmid.2.2.2.1
  have hstO : dw.stBid ∈ dw.ownedList := by simp [DeflateWitness.ownedList]
  have hpbO : dw.pbufBid ∈ dw.ownedList := by simp [DeflateWitness.ownedList]
  have hsbst : sb ≠ dw.stBid := fun e => Fsbo (e ▸ hstO)
  have hsbpb : sb ≠ dw.pbufBid := fun e => Fsbo (e ▸ hpbO)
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
    rcases hstx with hbad | ⟨sb', soff', dw0, _, _, _, _, _, _, hpt, _, _, _, _, _, _, _, _, _, _, hm0, hne0, _⟩
    · subst hbad; cases e1
    subst hpt; injection e1 with e1 e2; subst e1 e2
    exact ⟨by rw [hlib0.2.2.errnoBlkEq]; exact hne0, hm0⟩
  obtain ⟨⟨m7, hro, hmut1⟩, hadl1, hinv1, hlib1⟩ := ha
  have hltm : ∀ b, (mm.blocks b).isSome = true → b < mm.nextBlock := fun b hb' => by
    cases hm : mm.blocks b with
    | none => simp [hm] at hb'
    | some _ => exact lt_nextBlock_of_some hm
  have h71 : ∀ b, (mm.blocks b).isSome = true → m7.blocks b = mm.blocks b := fun b hb' => hro.2.1 b (hltm b hb')
  have h1m : ∀ b, b ≠ sb → (mm.blocks b).isSome = true → m1.blocks b = mm.blocks b :=
    fun b hb' hs' => (hmut1.2.1 b hb').trans (h71 b hs')
  have hsb7 : m7.blocks sb = some sblk := (h71 sb (by simp [hsblk])).trans hsblk
  obtain ⟨sblk1, hsb1, hmeta1, _⟩ := hmut1.2.2 _ hsb7
  have htc1 : TypedCell prog.tags m1 (.ptr sb soff) (.structTy "z_stream_s") :=
    typedCell_of_meta_dr (fun blk hb' => by
      rw [hsblk] at hb'; cases hb'
      exact ⟨sblk1, hsb1, hmeta1.1, hmeta1.2.1, hmeta1.2.2.1, hmeta1.2.2.2.1, hmeta1.2.2.2.2⟩) Ftc
  obtain ⟨stblk, hstb, _⟩ := hinvm.owned_heap _ hstO
  have hS1 : m1.blocks dw.stBid = mm.blocks dw.stBid := h1m _ (Ne.symm hsbst) (by simp [hstb])
  have hT2 : ∀ fld, fld ≠ "pending" → readField? prog.tags m2 (.ptr dw.stBid 0) "internal_state" fld =
      readField? prog.tags mm (.ptr dw.stBid 0) "internal_state" fld :=
    fun fld hf => (hbo.2.2.2.1 fld hf).trans (readField?_congr_block _ hS1)
  have hN2 : ∀ fld, fld ≠ "pending" → readNatField? prog.tags m2 (.ptr dw.stBid 0) "internal_state" fld =
      readNatField? prog.tags mm (.ptr dw.stBid 0) "internal_state" fld :=
    fun fld hf => by unfold readNatField?; rw [hT2 fld hf]
  have hpdm : readNatField? prog.tags mm (.ptr dw.stBid 0) "internal_state" "pending" = some 0 :=
    hi.2.2.1 (Or.inl hs)
  have hpd1 : readNatField? prog.tags m1 (.ptr dw.stBid 0) "internal_state" "pending" = some 0 := by
    rw [readNatField?_congr_block _ hS1]; exact hpdm
  have hpd2 := hbo.2.2.1 0 hpd1
  obtain ⟨bv, hbvm, hbv8⟩ := dmg_bv8 h hxm hinvm
  have hbv2 := (hN2 _ (by decide)).trans hbvm
  have hpo2 := (hT2 "pending_out" (by decide)).trans hi.2.2.2.2.2.2.1
  have hsym2 := (hN2 "sym_next" (by decide)).trans (hi.2.2.2.2.2.1 _ hs (by decide))
  -- the header
  obtain ⟨owned, hd, _, _, hown, hgzm, _, _, hphase⟩ :=
    hi.2.2.2.1 (fun sv hsv => by rw [hs] at hsv; injection hsv with e; subst e; simp)
  obtain ⟨hready, hcase⟩ := hphase _ hs (by decide) (by decide)
  have hgzm2 := (hT2 "gzhead" (by decide)).trans hgzm
  rw [hgzm2] at hgz2; injection hgz2 with e; subst e
  rcases hcase with h0 | ⟨hdS, _, _⟩
  · cases h0
  have hdj : DisjointFrom (.ptr hb ho) owned := by
    rcases hready with h0 | ⟨_, hdj, _⟩
    · cases h0
    · exact hdj
  have hbS : hb ≠ dw.stBid := fun e => hdj hb rfl (hown _ (e ▸ hstO))
  have hbP : hb ≠ dw.pbufBid := fun e => hdj hb rfl (hown _ (e ▸ hpbO))
  have hbSb : hb ≠ sb := fun e => hdS.1 hb rfl (by rw [e]; rfl)
  have HFm := dmg_hf_of_ready hok_h hready
  have hHm2 : m2.blocks hb = mm.blocks hb :=
    (dmg_bo_blk hbo (by rw [h1m hb hbSb HFm.blk]; exact HFm.blk) hbS hbP).trans (h1m hb hbSb HFm.blk)
  have H2 := HFm.congr hHm2
  have hgz2 : readField? prog.tags m2 (.ptr dw.stBid 0) "internal_state" "gzhead" = some (.ptr hb ho) := hgzm2
  rw [dmg_else_eq]
  dsimp only [dmS]
  rw [vcStmtGen_block_cons_mk, dmg_else_split]
  obtain ⟨s1, r1, y1, s2', r2', y2, htl⟩ := dmg_else_tl
  rw [htl]
  refine vcStmtListGen_append (J := fun s' => ∃ m4, DMGzBytesOut prog gEnv m0 os0 m2 m4 os sb soff dw 7 ∧
      s' = dmS sb soff flush dw.stBid lf m4 os) (fun _ => rfl) (fun _ => rfl)
    (dmg_else_bytes h userExt B hbo.1 hbo.2.1 Fsbo hpo2 hpd2 (by omega) hsym2 hbv2 hbv8 hgz2 hbS hbP H2 Fne
      (fun m4 h4 => ⟨m4, h4, rfl⟩)) ?_
  rintro s' ⟨m4, hb4, rfl⟩
  have hT4 : ∀ fld, fld ≠ "pending" → readField? prog.tags m4 (.ptr dw.stBid 0) "internal_state" fld =
      readField? prog.tags m2 (.ptr dw.stBid 0) "internal_state" fld := hb4.2.2.2.1
  have hN4 : ∀ fld, fld ≠ "pending" → readNatField? prog.tags m4 (.ptr dw.stBid 0) "internal_state" fld =
      readNatField? prog.tags m2 (.ptr dw.stBid 0) "internal_state" fld :=
    fun fld hf => by unfold readNatField?; rw [hT4 fld hf]
  have H4 := H2.congr (dmg_bo_blk hb4 H2.blk hbS hbP)
  refine vcStmtListGen_append (J := fun s' => ∃ m5, (m5 = m4 ∨ DMGzBytesOut prog gEnv m0 os0 m4 m5 os sb soff dw 2) ∧
      s' = dmS sb soff flush dw.stBid lf m5 os) (fun _ => rfl) (fun _ => rfl) ?_ ?_
  · rw [vcStmtListGen_singleton_mk]
    exact dmg_else_extra h userExt B hb4.1 hb4.2.1 Fsbo ((hT4 _ (by decide)).trans hpo2) (hb4.2.2.1 _ hpd2)
      (by omega) ((hN4 _ (by decide)).trans hsym2) ((hN4 _ (by decide)).trans hbv2) hbv8
      ((hT4 _ (by decide)).trans hgz2) hbS hbP H4 Fne (fun m5 h5 => ⟨m5, h5, rfl⟩)
  rintro s' ⟨m5, h5, rfl⟩
  obtain ⟨p5, hlib5, hinv5, hT5, hpd5, hS5, H5⟩ : ∃ p5, LibGlobalsOk prog gEnv m0 os0 m5 os ∧
      DeflateStateInv prog.tags gEnv m5 (.ptr sb soff) dw ∧
      (∀ fld, fld ≠ "pending" → readField? prog.tags m5 (.ptr dw.stBid 0) "internal_state" fld =
        readField? prog.tags m2 (.ptr dw.stBid 0) "internal_state" fld) ∧
      readNatField? prog.tags m5 (.ptr dw.stBid 0) "internal_state" "pending" = some p5 ∧
      m5.blocks sb = m1.blocks sb ∧ DMGzHF prog m5 hb ho := by
    have hS4 : m4.blocks sb = m1.blocks sb :=
      (dmg_bo_blk hb4 (by rw [dmg_bo_blk hbo (by simp [hsb1]) hsbst hsbpb]; simp [hsb1]) hsbst hsbpb).trans
        (dmg_bo_blk hbo (by simp [hsb1]) hsbst hsbpb)
    rcases h5 with rfl | h5
    · exact ⟨_, hb4.1, hb4.2.1, hT4, hb4.2.2.1 _ hpd2, hS4, H4⟩
    · exact ⟨_, h5.1, h5.2.1, fun fld hf => (h5.2.2.2.1 fld hf).trans (hT4 fld hf), h5.2.2.1 _ (hb4.2.2.1 _ hpd2),
        (dmg_bo_blk h5 (by rw [hS4]; simp [hsb1]) hsbst hsbpb).trans hS4, H4.congr (dmg_bo_blk h5 H4.blk hbS hbP)⟩
  have htc5 : TypedCell prog.tags m5 (.ptr sb soff) (.structTy "z_stream_s") := by
    rcases htc1 with ⟨_, _, blk, hinj, hb', hp, hin, hal⟩; cases hinj
    exact ⟨_, _, blk, rfl, hS5.trans hb', hp, hin, hal⟩
  obtain ⟨a1, ha1⟩ := hadl1
  refine vcStmtListGen_append (J := fun s' => ∃ m6, (m6 = m5 ∨ DMGzAdlerSet prog gEnv m0 os0 m5 m6 os sb soff dw) ∧
      s' = dmS sb soff flush dw.stBid lf m6 os) (fun _ => rfl) (fun _ => rfl) ?_ ?_
  · rw [vcStmtListGen_singleton_mk]
    refine dmg_else_hcrc h userExt B hlib5 hinv5 htc5 hs0 hs1 ((hT5 _ (by decide)).trans hpo2) hpd5
      ((readNatField?_congr_block _ hS5).trans ha1) ((hT5 _ (by decide)).trans hgz2) hbS H5
      (fun m6 h6 => ⟨m6, ?_, rfl⟩)
    rcases h6 with rfl | ⟨⟨m7', hro', hmut'⟩, bv', hrd'⟩
    · exact Or.inl rfl
    · obtain ⟨i6, l6, a6⟩ := dmg_adler_facts h hinv5 hlib5 Fsbo (hS5.trans hsb1) hsbne hm0sb hs0 hs1 hro' hmut' hrd'
      exact Or.inr ⟨⟨m7', hro', hmut'⟩, a6, i6, l6⟩
  rintro s' ⟨m6, h6, rfl⟩
  have hinv6 : DeflateStateInv prog.tags gEnv m6 (.ptr sb soff) dw := by
    rcases h6 with rfl | h6
    · exact hinv5
    · exact h6.2.2.1
  dsimp only [dmS]
  rw [vcStmtListGen_cons_mk]
  refine dmg_gzidx_write h userExt B hinv6 (fun m8 hm8 hr8 => ?_)
  dsimp only [dmS]
  rw [vcStmtListGen_singleton_mk]
  have hinv8 := dmg_inv_after_gzidx h hinv6 Fsbo Fne hm8 (g := 0) (by unfold readNatField?; rw [hr8]; rfl)
  refine dmg_status_write (k := 69) h userExt B hinv8 (fun m9 hm9 hr9 => ?_)
  obtain ⟨hi', hn'⟩ := hfin' m4 hb4 m5 h5 m6 h6 m8 hm8 hr8 m9 hm9 hr9
  show dmgJ prog gEnv m0 os0 m3 os sb soff flush dw.stBid dw lf 1
    ((((dmS sb soff flush dw.stBid lf m9 os)).exitBlock (List.length (dmRegs3 sb soff flush dw.stBid
      (BitVec.ofInt IntKind.i32.bits lf))) [].length).exitBlock 4 0)
  exact ⟨m9, hi', hn', by simp [dmS, dmRegs3, SymState.exitBlock]⟩

end Zlib.Proof.DeflateMainGz

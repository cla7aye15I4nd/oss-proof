import Zlib.Proof.Gzwrite.Wr.SmallF

/-! # `gz_write`, small-write loop body: assembly (`Zlib.Proof.GzwriteWrSmallG`)

`gzww_small_body`: `GzwwSmallBodyHyp` from parts 1-6 (`gzww_small_decls`, `gzww_small_s1`, `gzww_small_s2`,
`gzww_small_s5`, `gzww_in_bytes_step`, `gzww_small_s6`, `gzww_small_s8`, `gzww_small_s10`) and the new head
relation after a successful `gz_comp`; the measure `2 * len + [avail_in ≠ 0]` decreases (a full buffer makes
`copy = 0`, then `gz_comp` drains it). -/

namespace Zlib.Proof.GzwriteWr
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzwrite Zlib.Proof Zlib.Proof.GzlibCore
set_option maxRecDepth 200000

private theorem gzww_ar1 (hvn cpn o a sz bs : Nat) (h1 : hvn = o + a) (h2 : cpn ≤ sz - (o + a)) (h3 : o + a ≤ sz)
    (h4 : 2 * sz ≤ bs) : hvn + cpn ≤ bs := by omega
private theorem gzww_ar2 (X cpn ln bs : Nat) (h1 : X + ln ≤ bs) (h2 : cpn ≤ ln) : X + cpn ≤ bs := by omega
private theorem gzww_ar3 (o a cpn sz : Nat) (h2 : cpn ≤ sz - (o + a)) (h3 : o + a ≤ sz) : o + a + cpn ≤ sz := by
  omega
private theorem gzww_ar4 (cpn ln : Nat) (p : Int) (h1 : cpn ≤ ln) (h2 : (ln : Int) ≤ 2 ^ 63 - 1 - p) :
    (cpn : Int) ≤ 2 ^ 63 - 1 - p := by omega
private theorem gzww_ar6 (l2 ln cpn sz o a ind : Nat) (h1 : l2 = ln - cpn) (h2 : cpn = min (sz - (o + a)) ln)
    (h3 : 0 < ln) (h4 : 0 < sz) (h5 : a = 0 → o = 0) (h6 : ind = if a = 0 then 0 else 1) :
    2 * l2 + 0 < 2 * ln + ind := by
  by_cases ha : a = 0
  · have := h5 ha; subst ha; subst this; simp at h6; omega
  · simp [ha] at h6; omega
private theorem gzww_ar7 (offI : Int) (X lenN ln l2 cpn : Nat) (h0 : 0 ≤ offI) (h1 : offI.toNat + (lenN - ln) = X)
    (h2 : l2 = ln - cpn) (h3 : cpn ≤ ln) (h4 : ln ≤ lenN) :
    offI + ((lenN - l2 : Nat) : Int) = ((X + cpn : Nat) : Int) := by omega
private theorem gzww_ar8 (p : Int) (ln l2 cpn : Nat) (h0 : 0 ≤ p) (h1 : (ln : Int) ≤ 2 ^ 63 - 1 - p) (h2 : l2 = ln - cpn)
    (h3 : cpn ≤ ln) : 0 ≤ p + cpn ∧ (l2 : Int) ≤ 2 ^ 63 - 1 - (p + cpn) := by omega
private theorem gzww_ar5 (l2 ln lenN cpn : Nat) (h1 : l2 = ln - cpn) (h2 : ln ≤ lenN) : l2 ≤ lenN := by omega

theorem gzww_small_body {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) {userExt : ExtHandler}
    (Cc : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) gzwriteTU_fn_gz_comp
      (GzCompPre prog gEnv m0 os0) (GzCompPostC2 prog gEnv m0 os0))
    {contracts : ContractEnv} (hctr : contracts "gz_comp" = some Cc.spec.toCallContract)
    (hlu_m : contracts "memcpy" =
      some (memcpySpec (cfg := zlibPointerConfig) (ext := zlibExt userExt) h.prog_fns_memcpy
        (gzww_zlibExt_memcpy_iff userExt)).toCallContract)
    {L : Nat → Option LoopAnn} (hl0 : L 0 = some (gzwwSmallAnn prog.tags (GzwwSmallP prog gEnv m0 os0))) :
    GzwwSmallBodyHyp prog gEnv m0 os0 contracts L := by
  intro m os gw bufPtr len m2 os2 gw2 roomV hstep F2 k hk b l mm oss hP kk hkk hnorm hJb
  obtain ⟨hl0', hll, ⟨sz, hszE, hlsz, hszH0⟩, hskH, ⟨p, hpH, hp0, hroomH⟩, ⟨bb, off, hb0, hoff0, hoff1, hbe⟩,
    hrdH, hW⟩ := id hP
  have hb2 : gw2.gzBid = gw.gzBid := F2.1.2.2.2.1
  have hpre2 : GzWriteStepPre prog gEnv m0 os0 m2 os2 gw2 := gzww_pre_of_post F2.1
  obtain ⟨gwH, hgH, FH, htight, hdisH⟩ := hW gw2 hb2 hpre2
  have FmH := gzw_frozenStepPost_trans F2 FH
  have hpreH : GzWriteStepPre prog gEnv m0 os0 mm oss gwH := gzww_pre_of_post FH.1
  have hpos : 0 < sz := by omega
  have hhk : kk.onReturn = (fnEntryPost gzwriteTU_fn_gz_write (GzWritePostC prog gEnv m0 os0) m os
      [.ptr gw.gzBid 0, bufPtr, .int .u64 len]).onReturn := hkk.trans hk
  -- the user buffer pointer as `ofNat`
  have hX : off.toInt + ((len.toNat - l.toNat : Nat) : Int) = ((off.toInt.toNat + (len.toNat - l.toNat) : Nat) : Int) := by
    omega
  have hbX : b = .ptr bb (Int64.ofNat (off.toInt.toNat + (len.toNat - l.toNat))) := by
    rw [hbe, hX]; exact congrArg (Val.ptr bb) (congrArg Int64.ofBitVec (BitVec.ofInt_natCast 64 _))
  generalize hXd : off.toInt.toNat + (len.toNat - l.toNat) = X at hbX
  subst hbX
  obtain ⟨b1, o1, bblk, he1, hbb, hbin0, hbby0⟩ := id hrdH
  simp only [Val.ptr.injEq] at he1; obtain ⟨rfl, rfl⟩ := he1
  have hXlt : X < 2 ^ 63 := by omega
  have hXT := int64_ofNat_toInt_of_lt hXlt
  rw [inBounds_iff, hXT] at hbin0
  have hbbsz := block_size_lt_2_63 bblk
  have hbnot : ∀ x, x ∈ gwH.ownedList → bb ≠ x := fun x hx e => hdisH bb rfl (Or.inl (e ▸ hx))
  have hbgz : bb ≠ gwH.gzBid := hbnot _ (by simp [GzWitness.ownedList])
  refine gzww_small_decls hl0 (fun k1 hk1r hk1n hk1b => ?_)
  rw [← hgH]
  refine gzww_small_s1 h hl0 hpreH (by rw [hgH]; exact hszH0) hpos (by rw [hgH]; exact htight)
    (fun m1 ib o a F1 hinw hinb havmm hblks1 hG1 hX1 => ?_)
  have hinv1 := F1.1.2.2.2.2.2.1
  have hmode1 := F1.1.2.2.2.2.2.2.1
  have hsz1 : readNatField? prog.tags m1 (.ptr gwH.gzBid 0) "gz_state" "size" = some sz := by
    unfold readNatField? at hszH0 ⊢; rw [hG1 "size" _ (by gz_schema_field_tac) (by decide), hgH]; exact hszH0
  obtain ⟨ib', blk1, hinw', hblk1, h2sz1, hin1⟩ := gzww_in_field hinv1 hmode1 hsz1 hpos
  rw [hinw] at hinw'; cases hinw'
  have hgzb1 := hinv1.2.1
  obtain ⟨_, _, ⟨_, _, _, hpath1⟩, _⟩ := id hinv1
  have hsat0 := gzState_to_structAt_empty h hgzb1 hpath1
  have hz0 : StructAt prog.tags m1 gwH.gzBid 136 zStreamSchema true FieldVals.empty := by
    have h136 : Int64.ofInt ((0 : Int64).toInt + 136) = 136 := by decide
    have := gzState_strm_member hsat0 (zStreamLayoutOK_of_init h); rw [h136] at this; exact this
  have hib_own : ib ∈ gwH.ownedList := by simp [GzWitness.ownedList, hinw]
  obtain ⟨blkP, hbP, _, hperm⟩ := hinv1.owned_heap ib hib_own
  rw [hblk1] at hbP; cases hbP
  have hbib : bb ≠ ib := hbnot ib hib_own
  have hgzib : gwH.gzBid ≠ ib := gzw_ne_in hinv1.1 hinw (by simp [GzWitness.ownedList])
  refine gzww_small_s2 h hl0 hsat0 hz0 hinb hin1 hsz1 hblk1 h2sz1 (fun hv cp hhv hcp => ?_)
  obtain ⟨hav1, hni1, hoa, ha0o, hby1⟩ := hinb
  have hcpl : cp.toNat ≤ l.toNat := by rw [hcp]; exact Nat.min_le_right _ _
  have hcps : cp.toNat ≤ sz - (o + a) := by rw [hcp]; exact Nat.min_le_left _ _
  have hbb1 : m1.blocks bb = some bblk := by rw [hblks1 bb hbgz]; exact hbb
  have hXl : X + l.toNat ≤ bblk.size := by have := hbin0.2; simpa using this
  refine gzww_small_s5 h hlu_m hl0 hsat0 hin1 hblk1 hperm (gzww_ar1 _ _ _ _ _ _ hhv hcps hoa h2sz1) hbb1
    (gzww_ar2 _ _ _ _ hXl hcpl) hbib
    (fun j hj => by
      obtain ⟨u, hu⟩ := hbby0 j (Nat.lt_of_lt_of_le hj hcpl)
      exact ⟨u, by rw [hXT] at hu; simpa using hu⟩)
    (fun m2' hmutC hothC hbyC => ?_)
  have F2' := gzww_in_bytes_step F1 hinw hmutC
  have hgz2 : m2'.blocks gwH.gzBid = m1.blocks gwH.gzBid := hothC _ hgzib
  refine gzww_small_s6 h hl0 F2' hinw (by rw [readNatField?_congr_block prog.tags hgz2]; exact hsz1) hpos
    (by rw [readNatField?_congr_block prog.tags hgz2]; exact hav1)
    (by rw [readField?_congr_block prog.tags hgz2]; exact hni1) (gzww_ar3 _ _ _ _ hcps hoa)
    (fun blk hb j hj => ?_)
    (by rw [readIntField?_congr_block prog.tags hgz2]; unfold readIntField? at hskH ⊢
        rw [hG1 "skip" _ (by gz_schema_field_tac) (by decide), hgH]; exact hskH)
    (by rw [readIntField?_congr_block prog.tags hgz2]; unfold readIntField? at hpH ⊢
        rw [hX1 "pos" (Or.inr (Or.inr rfl)), hgH]; exact hpH)
    hp0 (gzww_ar4 _ _ _ hcpl hroomH)
    (fun m4 F4 hav4 hni4 hp4 hG4 hblk4 => ?_)
  · obtain ⟨blk', hb', _, hbeq⟩ := hmutC.2.2 blk1 hblk1
    rw [hb'] at hb; cases hb
    have key : ∀ (j a o hvn cpn : Nat), hvn = o + a → j < a + cpn → ¬ j < a → j - a < cpn ∧ o + a + (j - a) = o + j :=
      by intros; omega
    have key2 : ∀ (j a o hvn : Nat), hvn = o + a → j < a → o + j < hvn := by intros; omega
    by_cases hja : j < a
    · rw [hbeq (o + j) (Or.inl (key2 _ _ _ _ hhv hja))]; exact hby1 blk1 hblk1 j hja
    · obtain ⟨k1, k2⟩ := key _ _ _ _ _ hhv hj hja
      have := hbyC blk hb' (j - a) k1
      rw [hhv] at this
      rwa [k2] at this
  have hbb4 : m4.blocks bb = some bblk := by rw [hblk4 bb hbgz, hothC bb hbib]; exact hbb1
  refine gzww_small_s8 hl0 hbb4 (gzww_ar2 _ _ _ _ hXl hcpl) hcpl (fun l2 hl2 => ?_)
  rw [hgH]
  have F4f := gzw_frozenStepPost_trans FmH F4
  have hsz4 : readNatField? prog.tags m4 (.ptr gw.gzBid 0) "gz_state" "size" = some sz := by
    rw [← hgH]; unfold readNatField?; rw [hG4 "size" _ (by gz_schema_field_tac) (by decide) (by decide),
      readField?_congr_block prog.tags hgz2]
    unfold readNatField? at hsz1; exact hsz1
  have hsz4H' : readNatField? prog.tags m4 (.ptr gwH.gzBid 0) "gz_state" "size" = some sz := by rw [hgH]; exact hsz4
  have hin4 : readField? prog.tags m4 (.ptr gwH.gzBid 0) "gz_state" "in" = some (.ptr ib 0) := by
    rw [hG4 "in" _ (by gz_schema_field_tac) (by decide) (by decide), readField?_congr_block prog.tags hgz2]; exact hin1
  have hrest4H : GzWriteRest prog.tags m4 gwH.gzBid :=
    gzww_rest_of_vals hsz4H' hin4 hni4 hav4 (Or.inr ⟨o, rfl, by omega⟩)
  refine gzww_small_s10 h Cc hctr hl0 hstep F4f hgH hsz4 hpos (by rw [← hgH]; exact hrest4H)
    (gzww_ar5 _ _ _ _ hl2 hll) hk1r hhk hk1b hJb hk1n
    (fun m5 os5 gw5 S5 hl2ne hpost => ?_)
  obtain ⟨gwE, flE, r0, gwE', hargsE, hrv, _, hposE, hfldE, _, _, hcaseE, PE⟩ := hpost
  have hbE : gwE.gzBid = gwH.gzBid := by
    simp only [List.cons.injEq, Val.ptr.injEq, and_true] at hargsE; exact hargsE.1.symm
  have hflE : flE = BitVec.ofInt 32 0 := by
    simp only [List.cons.injEq, and_true] at hargsE
    obtain ⟨_, hf⟩ := hargsE; cases hf; rfl
  cases hrv
  have hbE' : gwE'.gzBid = gw.gzBid := by rw [PE.2.2.2.1, hbE, hgH]
  have hsz4H : readNatField? prog.tags m4 (.ptr gwH.gzBid 0) "gz_state" "size" = some sz := by rw [hgH]; exact hsz4
  obtain ⟨_, hsz5, _, nI5, aI5, hni5, hav5, _, _, _, hz5⟩ :=
    hcaseE sz _ (a + cp.toNat) (by rw [hbE]; exact hsz4H) hpos (by rw [hbE]; exact hni4) (by rw [hbE]; exact hav4)
  have ha5 : aI5 = 0 := hz5 (by rw [hflE]; decide) rfl
  subst ha5
  rw [hbE'] at hsz5 hni5 hav5
  have hp5 : readIntField? prog.tags m5 (.ptr gw.gzBid 0) "gzFile_s" "pos" = some (p + cp.toNat) := by
    rw [← hbE', hposE, hbE]; exact hp4
  have hsk5 : readIntField? prog.tags m5 (.ptr gw.gzBid 0) "gz_state" "skip" = some 0 := by
    have := hfldE "skip" (by simp)
    unfold readIntField?; rw [← hbE', this, hbE, hG4 "skip" _ (by gz_schema_field_tac) (by decide) (by decide),
      readField?_congr_block prog.tags hgz2, hG1 "skip" _ (by gz_schema_field_tac) (by decide), hgH]
    unfold readIntField? at hskH; exact hskH
  have hl0N : 0 < l.toNat := Nat.pos_of_ne_zero (fun h0 => hl0' (BitVec.eq_of_toNat_eq (by simpa using h0)))
  have hind : gzwwAvailInd prog.tags mm gw.gzBid = if a = 0 then 0 else 1 := by
    unfold gzwwAvailInd; rw [← hgH, havmm]; cases a <;> rfl
  have hind5 : gzwwAvailInd prog.tags m5 gw.gzBid = 0 := by unfold gzwwAvailInd; rw [hav5]; rfl
  have hcast : ∀ N : Nat, Int64.ofInt (N : Int) = Int64.ofNat N := fun N =>
    congrArg Int64.ofBitVec (BitVec.ofInt_natCast 64 _)
  -- the shifted user buffer
  have hsh := gzww_readable_shift hrdH hcpl
  rw [hXT, show (X : Int) + (cp.toNat : Int) = ((X + cp.toNat : Nat) : Int) by omega, hcast, ← hl2] at hsh
  have hrd4 : Readable m4 (.ptr bb (Int64.ofNat (X + cp.toNat))) l2.toNat := by
    obtain ⟨b1, o1, blk', he1, hb1, hin1', hby1'⟩ := hsh
    simp only [Val.ptr.injEq] at he1; obtain ⟨rfl, rfl⟩ := he1
    exact ⟨_, _, blk', rfl, by rw [hblk4 _ hbgz, hothC _ hbib, hblks1 _ hbgz]; exact hb1, hin1', hby1'⟩
  have hdis4 : DisjointFrom (.ptr bb (Int64.ofNat (X + cp.toNat)))
      (fun x => x ∈ gwH.ownedList ∨ x = oss.errnoBlk ∨ oss.strerrorBlk = some x) := fun x hx => by
    simp only [PtrBlock, Option.some.injEq] at hx; subst hx; exact hdisH _ rfl
  obtain ⟨hrd5, hdis5⟩ := gzww_buf_frame S5.1 hrd4 hdis4
  obtain ⟨hpz, hpb⟩ := gzww_ar8 p _ _ _ hp0 hroomH hl2 hcpl
  refine hnorm _ l2 m5 os5 ?_ ⟨hl2ne, gzww_ar5 _ _ _ _ hl2 hll, ⟨sz, hszE, hlsz, hsz5⟩, hsk5, ⟨p + cp.toNat, hp5,
    hpz, hpb⟩, ⟨bb, off, hb0, hoff0, hoff1, ?_⟩, hrd5, fun gwM hgM hpM => ?_⟩
  · show 2 * l2.toNat + gzwwAvailInd prog.tags m5 gw.gzBid < 2 * l.toNat + gzwwAvailInd prog.tags mm gw.gzBid
    rw [hind5]
    exact gzww_ar6 _ _ _ _ _ _ _ hl2 hcp hl0N hpos ha0o hind
  · rw [gzww_ar7 off.toInt X len.toNat l.toNat l2.toNat cp.toNat hoff0 hXd hl2 hcpl hll, hcast]
  · have e : gwM = gw2 := gzww_gw_unique hpM.2.1 F2.1.2.2.2.2.2.1 (hgM.trans hb2.symm) hpM.2.2.1
    subst e
    refine ⟨gw5, by rw [S5.1.2.2.2.1, hgH], gzw_frozenStepPost_trans FH (gzw_frozenStepPost_trans F4 S5),
      fun sz' _ _ => ⟨nI5, 0, hni5, hav5, Or.inl rfl⟩, hdis5⟩

end Zlib.Proof.GzwriteWr

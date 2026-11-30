import Zlib.Proof.Gzwrite.Init.Wire2
import Zlib.Proof.Gzwrite.InvRestore

/-! # `gz_init`: the direct-mode `return 0` (`Zlib.Proof.GzwriteInitDirect`)

Proves `GzInitDirectRetHyp`: after `in = malloc(2*want)`, `next_in = NULL`, `size = want` with `direct ≠ 0`, the
write-mode invariant holds for `{gw with in? := some bid}` (the `size = 0 → size > 0` builder) and the frozen
`gz_init` post follows. -/

namespace Zlib.Proof
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzwrite Zlib.Proof.GzlibCore
set_option maxRecDepth 200000

theorem gzInitDirectRet_holds {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) : GzInitDirectRetHyp prog gEnv m0 os0 := by
  intro m os gz m'' os' hok m1 m2 hmut1 hni1 hmut2 ⟨w, hw, hsz2⟩ ⟨d, hd, hd0⟩
  obtain ⟨_, n, bid, m', _, hp, hpo, hn, hwr⟩ := hok
  obtain ⟨gw, hargs, hstep, hsize0⟩ := hp
  have hg : gw.gzBid = gz := by
    simp only [List.cons.injEq, Val.ptr.injEq, and_true] at hargs; exact hargs.symm
  subst hg
  have hPRE := hstep
  obtain ⟨hlib, hinv, hmode, hfresh, hstr, _⟩ := hstep
  obtain ⟨hos, hle, hres⟩ := hpo
  subst os'
  rcases hres with ⟨hnull, _⟩ | ⟨n', bid', blk, hargs', hrv, _, hge, hlt2, hnone, hsome, hbsz, hbal, hbp, hbk, _, hoth⟩
  · cases hnull
  injection hrv with hrv1 _; subst hrv1
  cases hargs'
  have hgz_own : gw.gzBid ∈ gw.ownedList := by simp [GzWitness.ownedList]
  have hbid_not : bid ∉ gw.ownedList := fun hm => by
    obtain ⟨blk', hb', _⟩ := hinv.owned_heap bid hm; rw [hnone] at hb'; cases hb'
  obtain ⟨gzBlk, hgzb, hgzk, hgzp, hgzsz, hgzal⟩ := hinv.2.1
  have hgz_ne : gw.gzBid ≠ bid := fun e => by rw [e, hnone] at hgzb; cases hgzb
  have hne_err : gw.gzBid ≠ os.errnoBlk := by rw [hlib.2.2.errnoBlkEq]; exact (hfresh _ hgz_own).2
  have hgz' : m'.blocks gw.gzBid = some gzBlk := (hoth _ hgz_ne).trans hgzb
  -- the `in` store as a `MemMutRange`
  obtain ⟨plen, _, _, hpath⟩ := hinv.2.2.1
  have hsat' := gzState_to_structAt_empty h ⟨gzBlk, hgz', hgzk, hgzp, hgzsz, hgzal⟩
    (by rw [readField?_congr_block prog.tags (hoth _ hgz_ne)]; exact hpath)
  obtain ⟨m3, hw3, hsat3, hmut0⟩ := hsat'.writeField_some
    (by gz_schema_field_tac : gzStateSchema.field? "in" = some _) rfl (vst_ptr (ty := (CTy.int IntKind.u8).ptr) bid 0)
  have hm3 : m3 = m'' := Option.some.inj (hw3.symm.trans hwr)
  subst m3
  obtain ⟨gzB3, hgz3, hmeta3, _⟩ := hmut0.2.2 gzBlk hgz'
  obtain ⟨gzB1, hgz1, hmeta1, _⟩ := hmut1.2.2 gzB3 hgz3
  obtain ⟨gzB2, hgz2, hmeta2, _⟩ := hmut2.2.2 gzB1 hgz1
  -- the overall effect
  let L : List (BlockId × Nat × Nat) := [(gw.gzBid, 48, 56), (gw.gzBid, 136, 144), (gw.gzBid, 40, 44)]
  have heff : OSLocalEffect m m2 os os L (fun _ => False) (fun b => b = bid) (fun _ => False) :=
    ((((OSLocalEffect.of_malloc_ok (os := os) hle hge hlt2 hnone hsome hbp hbk hoth).mono
      (fun _ _ h => False.elim (inMutRanges_nil _ _ h)) (fun _ h => False.elim (touchesBlock_nil _ h))
      (fun _ h => h) (fun _ h => h) (mr2 := L)).step_range_mem hmut0 (by simp [hgz']) (.head _)
        (Nat.le_refl _) (Nat.le_refl _)).step_range_mem hmut1 (by simp [hgz3]) (.tail _ (.head _))
        (Nat.le_refl _) (Nat.le_refl _)).step_range_mem hmut2 (by simp [hgz1]) (.tail _ (.tail _ (.head _)))
        (Nat.le_refl _) (Nat.le_refl _)
  have hL : ∀ x, TouchesBlock L x → x = gw.gzBid := by
    rintro x ⟨r, hr, hrx⟩
    simp only [L, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl <;> exact hrx.symm
  have hG : ∀ fld fd, gzStateSchema.field? fld = some fd →
      (fd.off + fd.sz ≤ 40 ∨ (44 ≤ fd.off ∧ fd.off + fd.sz ≤ 48) ∨ (56 ≤ fd.off ∧ fd.off + fd.sz ≤ 136)) →
      readField? prog.tags m2 (.ptr gw.gzBid 0) "gz_state" fld = readField? prog.tags m (.ptr gw.gzBid 0) "gz_state" fld :=
    fun fld fd hf hc => readField?_gz_of_osLocalEffect h heff hgzb hne_err id (fun _ => rfl) hf
      (fun r hr _ => by
        simp only [L, List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl <;> (dsimp only; omega))
  have hS : ∀ fld fd, zStreamSchema.field? fld = some fd → 8 ≤ fd.off →
      readField? prog.tags m2 (.ptr gw.gzBid 136) "z_stream_s" fld = readField? prog.tags m (.ptr gw.gzBid 136) "z_stream_s" fld :=
    fun fld fd hf hc => readField?_strm_of_osLocalEffect h heff hgzb hne_err id (fun _ => rfl) hf
      (fun r hr _ => by
        simp only [L, List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl <;> (dsimp only; omega))
  have hX : ∀ fld, (fld = "have" ∨ fld = "next" ∨ fld = "pos") →
      readField? prog.tags m2 (.ptr gw.gzBid 0) "gzFile_s" fld = readField? prog.tags m (.ptr gw.gzBid 0) "gzFile_s" fld :=
    fun fld hf => by
      rw [gzw_readField_x_of_memMutRange h hmut2 hgz1 hne_err (by decide) fld hf,
        gzw_readField_x_of_memMutRange h hmut1 hgz3 hne_err (by decide) fld hf,
        gzw_readField_x_of_memMutRange h hmut0 hgz' hne_err (by decide) fld hf,
        readField?_congr_block prog.tags (hoth _ hgz_ne)]
  -- values in `m2`
  have hin2 : readField? prog.tags m2 (.ptr gw.gzBid 0) "gz_state" "in" = some (.ptr bid 0) := by
    have heff' : OSLocalEffect m'' m2 os os [(gw.gzBid, 136, 144), (gw.gzBid, 40, 44)] (fun _ => False)
        (fun _ => False) (fun _ => False) :=
      ((OSLocalEffect.refl_mr m'' os _).step_range_mem hmut1 (by simp [hgz3]) (.head _) (Nat.le_refl _) (Nat.le_refl _)).step_range_mem
        hmut2 (by simp [hgz1]) (.tail _ (.head _)) (Nat.le_refl _) (Nat.le_refl _)
    rw [readField?_gz_of_osLocalEffect h heff' hgz3 hne_err id (fun _ => rfl)
      (by gz_schema_field_tac : gzStateSchema.field? "in" = some _)
      (fun r hr _ => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl <;> (dsimp only; omega))]
    exact structAt_readField?_eq_i hsat3 rfl (by gz_schema_field_tac) (by vc_field_vals_tac)
  have hni2 : readField? prog.tags m2 (.ptr gw.gzBid 136) "z_stream_s" "next_in" = some .null := by
    have heff' : OSLocalEffect m1 m2 os os [(gw.gzBid, 40, 44)] (fun _ => False) (fun _ => False) (fun _ => False) :=
      (OSLocalEffect.refl_mr m1 os _).step_range_mem hmut2 (by simp [hgz1]) (.head _) (Nat.le_refl _) (Nat.le_refl _)
    rw [readField?_strm_of_osLocalEffect h heff' hgz1 hne_err id (fun _ => rfl)
      (by gz_schema_field_tac : zStreamSchema.field? "next_in" = some _)
      (fun r hr _ => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; subst hr; dsimp only; omega)]
    exact hni1
  have hsz2N : readNatField? prog.tags m2 (.ptr gw.gzBid 0) "gz_state" "size" = some w := by
    have hwlt := readNatField?_u32_lt (gzStateLayoutOK_of_init h) rfl (by gz_schema_field_tac) rfl hw
    unfold readNatField?; rw [hsz2]
    show some (BitVec.ofNat 32 w).toNat = some w
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hwlt]
  have hb2 : m2.blocks bid = some blk :=
    ((hmut2.2.1 bid hgz_ne.symm).trans ((hmut1.2.1 bid hgz_ne.symm).trans (hmut0.2.1 bid hgz_ne.symm))).trans hsome
  -- the new witness and its invariant
  let gw1 : GzWitness := { gw with in? := some bid }
  rcases hinv with ⟨hnd, _, ⟨plen, hp_blk, hp_str, hp_fld⟩, hmsg, mode, fd, size, want, direct, again, past, level,
    strat, skip, err, xHave, xPos, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13,
    b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, _, hmw, hsz0, _, _⟩
  rw [hmode] at f1; cases f1
  rw [hsize0] at f3; cases f3
  rw [hw] at f4; cases f4
  rw [hd] at f5; cases f5
  obtain ⟨hin0, hout0, hst0, hxh0, _, hav0, _, hdir01⟩ := hsz0 rfl
  have hperm : gw1.ownedList = gw.ownedList ++ [bid] := by
    simp [gw1, GzWitness.ownedList, hin0, hout0, hst0, GzWitness.streamOwnedList]
  have hnd1 : gw1.ownedList.Nodup := by
    rw [hperm]; exact (List.perm_append_singleton bid gw.ownedList).nodup_iff.mpr (List.nodup_cons.mpr ⟨hbid_not, hnd⟩)
  have hbid1 : bid ∈ gw1.ownedList := by rw [hperm]; simp
  have hsub : ∀ b, b ∈ gw.ownedList → b ∈ gw1.ownedList := fun b hb => by rw [hperm]; simp [hb]
  have hpa : m2.blocks gw.pathBid = m.blocks gw.pathBid := by
    have hpo : gw.pathBid ∈ gw.ownedList := by simp [GzWitness.ownedList]
    have hpgz : gw.pathBid ≠ gw.gzBid := fun heq => by
      dsimp only [GzWitness.ownedList] at hnd; exact (List.nodup_cons.mp hnd).1 (by simp [heq])
    obtain ⟨pb, hpb, _⟩ := hp_blk
    exact heff.2.2.2.2.1 _ (by simp [hpb]) (fun ht => hpgz (hL _ ht)) id id
      (fun e => (hfresh _ hpo).2 (e.trans hlib.2.2.errnoBlkEq)) (fun _ => rfl)
  have rI : ∀ fld fd, gzStateSchema.field? fld = some fd →
      (fd.off + fd.sz ≤ 40 ∨ (44 ≤ fd.off ∧ fd.off + fd.sz ≤ 48) ∨ (56 ≤ fd.off ∧ fd.off + fd.sz ≤ 136)) → ∀ z,
      readIntField? prog.tags m (.ptr gw.gzBid 0) "gz_state" fld = some z →
      readIntField? prog.tags m2 (.ptr gw.gzBid 0) "gz_state" fld = some z := fun fld fd hf hc z hz => by
    unfold readIntField? at *; rw [hG fld fd hf hc]; exact hz
  have rN : ∀ fld fd, gzStateSchema.field? fld = some fd →
      (fd.off + fd.sz ≤ 40 ∨ (44 ≤ fd.off ∧ fd.off + fd.sz ≤ 48) ∨ (56 ≤ fd.off ∧ fd.off + fd.sz ≤ 136)) → ∀ z,
      readNatField? prog.tags m (.ptr gw.gzBid 0) "gz_state" fld = some z →
      readNatField? prog.tags m2 (.ptr gw.gzBid 0) "gz_state" fld = some z := fun fld fd hf hc z hz => by
    unfold readNatField? at *; rw [hG fld fd hf hc]; exact hz
  have hav2 : readNatField? prog.tags m2 (.ptr gw.gzBid 136) "z_stream_s" "avail_in" = some 0 := by
    unfold readNatField? at hav0 ⊢; rw [hS "avail_in" _ (by gz_schema_field_tac) (by decide)]; exact hav0
  have hmode2 : readIntField? prog.tags m2 (.ptr gw.gzBid 0) "gz_state" "mode" = some 31153 :=
    rI "mode" _ (by gz_schema_field_tac) (by decide) _ hmode
  have hinv2 : GzStateInvBase true true true prog.tags gEnv m2 gw1 := by
    refine ⟨hnd1, ⟨gzB2, hgz2, hmeta2.2.2.2.1.trans (hmeta1.2.2.2.1.trans (hmeta3.2.2.2.1.trans hgzk)),
        hmeta2.2.2.1.trans (hmeta1.2.2.1.trans (hmeta3.2.2.1.trans hgzp)),
        by rw [hmeta2.1, hmeta1.1, hmeta3.1]; exact hgzsz, by rw [hmeta2.2.1, hmeta1.2.1, hmeta3.2.1]; exact hgzal⟩,
      ⟨plen, hp_blk.congr_blocks hpa, strlenAt_congr_block hpa hp_str,
        by rw [hG "path" _ (by gz_schema_field_tac) (by decide)]; exact hp_fld⟩, ?_,
      _, _, _, _, _, _, _, _, _, _, _, _, _,
      hmode2, rI "fd" _ (by gz_schema_field_tac) (by decide) _ f2, hsz2N,
      rN "want" _ (by gz_schema_field_tac) (by decide) _ hw, rI "direct" _ (by gz_schema_field_tac) (by decide) _ hd,
      rI "again" _ (by gz_schema_field_tac) (by decide) _ f6, rI "past" _ (by gz_schema_field_tac) (by decide) _ f7,
      rI "level" _ (by gz_schema_field_tac) (by decide) _ f8, rI "strategy" _ (by gz_schema_field_tac) (by decide) _ f9,
      rI "skip" _ (by gz_schema_field_tac) (by decide) _ f10, rI "err" _ (by gz_schema_field_tac) (by decide) _ f11,
      by unfold readNatField? at f12 ⊢; rw [hX "have" (Or.inl rfl)]; exact f12,
      by unfold readIntField? at f13 ⊢; rw [hX "pos" (Or.inr (Or.inr rfl))]; exact f13,
      b1, b2, b3, b4, Or.inr rfl, b6, b7, b8, b9, b10, fun h7 => absurd h7 (by decide), ?_, fun h0 => absurd h0 (by omega),
      fun ⟨_, h7⟩ => absurd h7 (by decide), fun _ => ?_⟩
    · show match gw.msg? with
        | none => readField? prog.tags m2 (.ptr gw.gzBid 0) "gz_state" "msg" = some .null
        | some mb => ∃ mlen, HeapRwBlock m2 mb (mlen + 1) 1 ∧ m2.strlenAt mb 0 = some mlen ∧
            readField? prog.tags m2 (.ptr gw.gzBid 0) "gz_state" "msg" = some (.ptr mb 0)
      cases hmg : gw.msg? with
      | none => rw [hmg] at hmsg; rw [hG "msg" _ (by gz_schema_field_tac) (by decide)]; exact hmsg
      | some mb =>
        rw [hmg] at hmsg
        obtain ⟨mlen, hm_blk, hm_str, hm_fld⟩ := hmsg
        have hmo : mb ∈ gw.ownedList := by simp [GzWitness.ownedList, hmg]
        have hmb_ng : mb ≠ gw.gzBid := fun heq => by
          dsimp only [GzWitness.ownedList] at hnd; rw [hmg, heq] at hnd
          simp only [Option.toList_some, List.cons_append] at hnd; exact (List.nodup_cons.mp hnd).1 (by simp)
        obtain ⟨mbk, hmbk, _⟩ := hm_blk
        have hmb : m2.blocks mb = m.blocks mb := heff.2.2.2.2.1 _ (by simp [hmbk]) (fun ht => hmb_ng (hL _ ht)) id id
          (fun e => (hfresh _ hmo).2 (e.trans hlib.2.2.errnoBlkEq)) (fun _ => rfl)
        exact ⟨mlen, ⟨mbk, hmb.trans hmbk, by assumption⟩, strlenAt_congr_block hmb hm_str,
          by rw [hG "msg" _ (by gz_schema_field_tac) (by decide)]; exact hm_fld⟩
    · intro hm; obtain ⟨rst, hrst⟩ := hmw hm; exact ⟨rst, rI "reset" _ (by gz_schema_field_tac) (by decide) _ hrst⟩
    · refine ⟨hdir01 rfl, hxh0, bid, blk, rfl, hb2, hbk, hbp, by rw [hbsz, hn w hw]; exact Nat.le_refl _, by rw [hbal]; decide, hin2,
        fun _ => ⟨.null, 0, hni2, hav2, Or.inl ⟨rfl, Or.inl rfl⟩⟩, fun _ => ⟨hout0, hst0⟩, fun hd' => absurd hd' hd0⟩
  -- frame facts
  have hbid_m0 : (m0.blocks bid).isNone = true ∧ bid ≠ os0.errnoBlk := by
    have herr_ne : bid ≠ os0.errnoBlk := fun e => by
      obtain ⟨eb, heb, _⟩ := hlib.2.2.errnoValid
      rw [hlib.2.2.errnoBlkEq, ← e, hnone] at heb; cases heb
    refine ⟨?_, herr_ne⟩
    cases hm0 : m0.blocks bid with
    | none => rfl
    | some _ =>
      have := hlib.2.2.roGlobals bid (by simp [hm0]) herr_ne
      rw [hnone, hm0] at this; cases this
  have hfresh1 : HeapBlocksFreshFromLib m0 os0 gw1.ownedList := fun b hb => by
    rw [hperm] at hb
    rcases List.mem_append.mp hb with hb | hb
    · exact hfresh b hb
    · simp only [List.mem_singleton] at hb; subst hb; exact hbid_m0
  have hlib2 : LibGlobalsOk prog gEnv m0 os0 m2 os := OSLocalEffect.to_libGlobalsOk hlib heff
    (fun b hm0 _ => ⟨fun ht => (by
        have hb := hL _ ht; subst hb
        have h1 := (hfresh _ hgz_own).1; rw [Option.isNone_iff_eq_none] at h1; rw [h1] at hm0; cases hm0),
      id, id, fun _ => rfl⟩) (fun _ => rfl)
  have hstr2 : OsStrerrorValid m0 m2 os (fun b => b ∈ gw1.ownedList) := fun b hb => by
    obtain ⟨h1, h2, h3, blk', hblk', hk, hpm⟩ := hstr b hb
    have hnb : b ≠ bid := fun e => by rw [e, hnone] at hblk'; cases hblk'
    have hng : b ≠ gw.gzBid := fun e => h1 (e ▸ hgz_own)
    refine ⟨fun hb1 => ?_, h2, h3, blk', (heff.2.2.2.2.1 b (by simp [hblk']) (fun ht => hng (hL _ ht)) id id h3
      (fun _ => rfl)).trans hblk', hk, hpm⟩
    rw [hperm] at hb1
    rcases List.mem_append.mp hb1 with hb1 | hb1
    · exact h1 hb1
    · simp only [List.mem_singleton] at hb1; exact hnb hb1
  have hfp2 : FramePreserved m m2 (fun b =>
      b ∈ gw.ownedList ∨ b ∈ gw1.ownedList ∨ b = os.errnoBlk ∨ os.strerrorBlk = some b ∨ os.strerrorBlk = some b) :=
    OSLocalEffect.to_framePreserved heff
      (fun b _ hna => ⟨fun ht => hna (Or.inl ((hL _ ht) ▸ hgz_own)), id, id, fun e => hna (Or.inr (Or.inr (Or.inl e))),
        fun _ => rfl⟩)
      (fun b _ hna hb => hna (Or.inr (Or.inl (hb ▸ hbid1))))
  have hspp2 : StackPostPreserved m m2 (fun _ => False) := heff.to_stackPostPreserved_lib hlib rfl
    (fun b blk' hb hk => ⟨fun ht => (by
      have := hL _ ht; subst this; rw [hgzb] at hb; cases hb; rw [hgzk] at hk; cases hk), id⟩)
  have hnhl2 : NoHeapLeak m m2 (fun b => b ∈ gw1.ownedList) := OSLocalEffect.to_noHeapLeak heff (fun b hb => hb ▸ hbid1)
  have Pstep : GzWriteStepPost prog gEnv m0 os0 m os gw m2 os gw1 :=
    ⟨hlib2, rfl, rfl, rfl, rfl, hinv2, hmode2, hfresh1,
      fun b hb hnb => by
        rw [hperm] at hb
        rcases List.mem_append.mp hb with hb | hb
        · exact absurd hb hnb
        · simp only [List.mem_singleton] at hb; subst hb; simp [hnone],
      hstr2, fun b hb => Or.inl hb, hfp2, hspp2, hnhl2, gzStrmMsgSafe_of_write hmode2⟩
  refine gzw_initPostC_mk hPRE ⟨gw, 0, gw1, rfl, rfl, Or.inl (by decide), Pstep, fun fld hf => ?_,
    by unfold readIntField?; rw [hX "pos" (Or.inr (Or.inr rfl))], fun h1 => absurd h1 (by decide),
    fun _ => ⟨hav2, w, hsz2N, b3⟩⟩ ⟨Pstep, L, fun _ => False,
    (heff.mono (fun _ _ h => h) (fun _ h => h) (fun _ h => h)
      (fun b hb => ⟨hb ▸ hbid1, hb ▸ hbid_not⟩)).congr_freed
      (fun b => ⟨False.elim, fun ⟨h1, h2⟩ => h2 (hsub b h1)⟩), ?_⟩ (gzw_rest_of_null hni2 hav2)
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl <;> exact hG _ _ (by gz_schema_field_tac) (by decide)
  · intro b hb
    rcases hb with ht | hf
    · exact Or.inl ((hL _ ht) ▸ hgz_own)
    · exact hf.elim

end Zlib.Proof

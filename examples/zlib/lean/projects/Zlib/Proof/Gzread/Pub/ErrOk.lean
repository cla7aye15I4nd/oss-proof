import Zlib.Proof.Gzread.Pub.Ungetc.Ungetc5

/-! # `gz_error(state, Z_OK, NULL)` as a coherent read step (`Zlib.Proof.GzreadPubErrOk`) -/

namespace Zlib.Proof.GzreadPub
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof Zlib.Proof.GzlibCore
set_option maxRecDepth 200000

theorem gzrp_osEff_congr {m m' : Mem} {os os' : OSState} {mr : List (BlockId × Nat × Nat)}
    {mb a1 a2 f1 f2 : BlockId → Prop} (ha : ∀ b, a1 b ↔ a2 b) (hf : ∀ b, f1 b ↔ f2 b)
    (h : OSLocalEffect m m' os os' mr mb a1 f1) : OSLocalEffect m m' os os' mr mb a2 f2 := by
  have e1 : a1 = a2 := funext fun b => propext (ha b)
  have e2 : f1 = f2 := funext fun b => propext (hf b)
  subst e1 e2; exact h

theorem gzrp_mem_clear_msg {gw : GzWitness} {b : BlockId}
    (h : b ∈ ({ gw with msg? := none } : GzWitness).ownedList) : b ∈ gw.ownedList := by
  dsimp only [GzWitness.ownedList] at h ⊢
  rcases List.mem_cons.mp h with h | h
  · exact h ▸ List.mem_cons_self
  rcases List.mem_cons.mp h with h | h
  · exact List.mem_cons_of_mem _ (h ▸ List.mem_cons_self)
  refine List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ?_)
  rcases List.mem_append.mp h with hx | hx
  · rcases List.mem_append.mp hx with hx | hx
    · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (by simpa using hx)))
    · exact List.mem_append_left _ (List.mem_append_right _ hx)
  · exact List.mem_append_right _ hx

theorem gzrp_msg_of_not_clear {gw : GzWitness} {b : BlockId} (h1 : b ∈ gw.ownedList)
    (h2 : b ∉ ({ gw with msg? := none } : GzWitness).ownedList) : gw.msg? = some b := by
  refine Classical.byContradiction fun hne => h2 ?_
  dsimp only [GzWitness.ownedList] at h1 ⊢
  rcases List.mem_cons.mp h1 with h | h
  · exact h ▸ List.mem_cons_self
  rcases List.mem_cons.mp h with h | h
  · exact List.mem_cons_of_mem _ (h ▸ List.mem_cons_self)
  refine List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ?_)
  rcases List.mem_append.mp h with hx | hx
  · rcases List.mem_append.mp hx with hx | hx
    · rcases List.mem_append.mp hx with hx | hx
      · exact absurd (Option.mem_toList.mp hx) hne
      · exact List.mem_append_left _ (List.mem_append_left _ (by simpa using hx))
    · exact List.mem_append_left _ (List.mem_append_right _ hx)
  · exact List.mem_append_right _ hx

/-- A handle-footprint effect that frees the old message is a coherent read step to `{gw with msg? := none}`. -/
theorem gzrp_frozenStep_clearMsg {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m m1 : Mem} {os : OSState} {gw : GzWitness}
    (hpre : GzReadStepPre prog gEnv m0 os0 m os gw)
    {mr : List (BlockId × Nat × Nat)}
    (heff : OSLocalEffect m m1 os os mr (fun _ => False) (fun _ => False) (fun b => gw.msg? = some b))
    (htouch : ∀ b, TouchesBlock mr b → b ∈ gw.ownedList)
    (hinv1 : GzStateInv prog.tags gEnv m1 { gw with msg? := none })
    (hmode1 : readIntField? prog.tags m1 (.ptr gw.gzBid 0) "gz_state" "mode" = some 7247)
    (hms1 : GzStrmMsgSafe prog.tags m1 os gw.gzBid) :
    FrozenGzReadStepPost prog gEnv m0 os0 m os gw (fun _ => False) m1 os { gw with msg? := none } := by
  obtain ⟨hlib, hinv, _, hfresh, hsv, _⟩ := hpre
  have hmsg_own : ∀ b, gw.msg? = some b → b ∈ gw.ownedList := fun b hb => by simp [GzWitness.ownedList, hb]
  have hlib1 : LibGlobalsOk prog gEnv m0 os0 m1 os := OSLocalEffect.to_libGlobalsOk hlib heff
    (fun b hm0 _ => ⟨fun ht => (by
        have := (hfresh _ (htouch b ht)).1; rw [Option.isNone_iff_eq_none] at this; rw [this] at hm0; cases hm0),
      id, fun hf => (by
        have := (hfresh _ (hmsg_own b hf)).1; rw [Option.isNone_iff_eq_none] at this; rw [this] at hm0; cases hm0),
      fun _ => rfl⟩) (fun _ => rfl)
  have hsv1 : OsStrerrorValid m0 m1 os (fun b => b ∈ ({ gw with msg? := none } : GzWitness).ownedList) :=
    fun b hb => by
      obtain ⟨h1, h2, h3, blk, hblk, hk, hp⟩ := hsv b hb
      exact ⟨fun hm => h1 (gzrp_mem_clear_msg hm), h2, h3, blk,
        (heff.2.2.2.2.1 b (by rw [hblk]; rfl) (fun ht => h1 (htouch b ht)) id (fun hf => h1 (hmsg_own b hf)) h3
          (fun _ => rfl)).trans hblk, hk, hp⟩
  have FR : FramePreserved m m1 (fun b =>
      b ∈ gw.ownedList ∨ b ∈ ({ gw with msg? := none } : GzWitness).ownedList ∨ (fun _ => False) b ∨ b = os.errnoBlk ∨
        os.strerrorBlk = some b ∨ os.strerrorBlk = some b) :=
    OSLocalEffect.to_framePreserved heff
      (fun b _ hna => ⟨fun ht => hna (Or.inl (htouch b ht)), id, fun hf => hna (Or.inl (hmsg_own b hf)),
        fun e => hna (Or.inr (Or.inr (Or.inr (Or.inl e)))), fun _ => rfl⟩) (fun b _ _ h => h.elim)
  have SP : StackPostPreserved m m1 (fun _ => False) := heff.to_stackPostPreserved_lib hlib rfl
    (fun b blk hb hk => ⟨fun ht => (by
      obtain ⟨blk', h1, h2, _⟩ := hinv.owned_heap b (htouch b ht)
      rw [hb] at h1; cases h1; rw [hk] at h2; cases h2), id⟩)
  have NHL : NoHeapLeak m m1 (fun b => b ∈ ({ gw with msg? := none } : GzWitness).ownedList) :=
    OSLocalEffect.to_noHeapLeak heff (fun b h => h.elim)
  refine ⟨⟨hlib1, rfl, rfl, rfl, GzStateInvBase.weaken (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) hinv1, hmode1,
    fun b hb => hfresh b (gzrp_mem_clear_msg hb),
    fun b hb hn => absurd (gzrp_mem_clear_msg hb) hn, hsv1, fun b hb => Or.inl hb, FR, SP, NHL, hms1⟩,
    mr, fun _ => False, ?_, fun b hb => ?_⟩
  · exact gzrp_osEff_congr (fun b => ⟨fun h => h.elim, fun ⟨h1, h2⟩ => (h2 (gzrp_mem_clear_msg h1)).elim⟩)
      (fun b => ⟨fun h => gw_msg_owned_not_clear hinv.1 h, fun ⟨h1, h2⟩ => gzrp_msg_of_not_clear h1 h2⟩) heff
  · rcases hb with ht | h
    · exact Or.inl (htouch b ht)
    · exact h.elim

/-- The handle invariant after `gz_error(state, Z_OK, NULL)` (effect on bytes `[120, 136)`, the old message freed). -/
theorem gzrp_errOk_inv {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0)
    {m m3 : Mem} {os : OSState} {gw : GzWitness}
    (hlib : LibGlobalsOk prog gEnv m0 os0 m os) (hinv0 : GzStateInv prog.tags gEnv m gw)
    (hfresh : HeapBlocksFreshFromLib m0 os0 gw.ownedList)
    (hmode : readIntField? prog.tags m (.ptr gw.gzBid 0) "gz_state" "mode" = some 7247)
    (heff3 : OSLocalEffect m m3 os os [(gw.gzBid, 120, 136)] (fun _ => False) (fun _ => False)
      (fun b => gw.msg? = some b))
    (he3 : readIntField? prog.tags m3 (.ptr gw.gzBid 0) "gz_state" "err" = some 0)
    (hmsg3 : readField? prog.tags m3 (.ptr gw.gzBid 0) "gz_state" "msg" = some .null) :
    GzStateInv prog.tags gEnv m3 { gw with msg? := none } ∧
      readIntField? prog.tags m3 (.ptr gw.gzBid 0) "gz_state" "mode" = some 7247 ∧
      (∀ fld fd, gzStateSchema.field? fld = some fd → fd.off + fd.sz ≤ 120 →
        readField? prog.tags m3 (.ptr gw.gzBid 0) "gz_state" fld = readField? prog.tags m (.ptr gw.gzBid 0) "gz_state" fld) ∧
      (∀ fld fd, zStreamSchema.field? fld = some fd →
        readField? prog.tags m3 (.ptr gw.gzBid 136) "z_stream_s" fld = readField? prog.tags m (.ptr gw.gzBid 136) "z_stream_s" fld) := by
  have hgz_inv := hinv0
  rcases hgz_inv with ⟨hnd, hgz_blk, ⟨plen, ⟨pblk, hpb_m, hpk_m, hpp_m, _, _⟩, hplen_m, hpath_f⟩, hmsg_m,
    mode, _, size, want, _, _, past, _, _, skip, err, xHave, xPos, f1, _, f3, f4, _, _, f7, _, _, f10, f11, f12, f13,
    b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, hmr, _, hsz0, hread0, _⟩
  rw [hmode] at f1; cases f1
  have hgz_ne_err : gw.gzBid ≠ os.errnoBlk := by
    rw [hlib.2.2.errnoBlkEq]; exact (hfresh gw.gzBid (by simp [GzWitness.ownedList])).2
  have hgz_not_msg : ¬ (gw.msg? = some gw.gzBid) := fun hm => by
    dsimp only [GzWitness.ownedList] at hnd; rw [hm] at hnd; simp only [Option.toList_some, List.cons_append] at hnd
    exact (List.nodup_cons.mp hnd).1 (by simp)
  have hpr_e := fun (fld : String) (fd : FieldDesc) (hf : gzStateSchema.field? fld = some fd)
      (hd : 136 ≤ fd.off ∨ fd.off + fd.sz ≤ 120) =>
    readField?_gz_of_osLocalEffect h heff3 hgz_blk.choose_spec.1 hgz_ne_err hgz_not_msg (fun _ => rfl) hf
      (fun r hr _ => by simp only [List.mem_singleton] at hr; subst hr; exact hd)
  have hst_e := fun (fld : String) (fd : FieldDesc) (hf : zStreamSchema.field? fld = some fd) =>
    readField?_strm_of_osLocalEffect h heff3 hgz_blk.choose_spec.1 hgz_ne_err hgz_not_msg (fun _ => rfl) hf
      (fun r hr _ => by simp only [List.mem_singleton] at hr; subst hr; exact Or.inl (Nat.le_add_right _ _))
  have hdisj : ∀ r ∈ [(gw.gzBid, 120, 136)], (r.2.2 ≤ 24 ∨ 44 ≤ r.2.1) ∧ (r.2.2 ≤ 48 ∨ 88 ≤ r.2.1) ∧
      (r.2.2 ≤ 96 ∨ 112 ≤ r.2.1) ∧ (r.2.2 ≤ 136 ∨ 144 ≤ r.2.1) ∧ (r.2.2 ≤ 148 ∨ 248 ≤ r.2.1) := by
    intro r hr; simp only [List.mem_singleton] at hr; subst hr; dsimp only; decide
  obtain ⟨_, how, _, eof, _, _, _, j4, _⟩ := hmr rfl
  have hxh : readField? prog.tags m3 (.ptr gw.gzBid 0) "gzFile_s" "have" =
      readField? prog.tags m (.ptr gw.gzBid 0) "gzFile_s" "have" :=
    readField?_eq_of_osLocalEffect_ranges heff3 hgz_blk.choose_spec.1 hgz_ne_err
      hgz_not_msg (fun _ => rfl) (h.base.prog_tags_eq ▸ fieldLayout_gzFile_s_have) (by decide)
      (fun r hr _ => by simp only [List.mem_singleton] at hr; subst hr; rw [sizeofTy_int]; dsimp only; decide)
  have hxp : readField? prog.tags m3 (.ptr gw.gzBid 0) "gzFile_s" "pos" =
      readField? prog.tags m (.ptr gw.gzBid 0) "gzFile_s" "pos" :=
    readField?_eq_of_osLocalEffect_ranges heff3 hgz_blk.choose_spec.1 hgz_ne_err
      hgz_not_msg (fun _ => rfl) (h.base.prog_tags_eq ▸ fieldLayout_gzFile_s_pos) (by decide)
      (fun r hr _ => by simp only [List.mem_singleton] at hr; subst hr; rw [sizeofTy_typedef, sizeofTy_int]; dsimp only; decide)
  have hxn : readField? prog.tags m3 (.ptr gw.gzBid 0) "gzFile_s" "next" =
      readField? prog.tags m (.ptr gw.gzBid 0) "gzFile_s" "next" :=
    readField?_eq_of_osLocalEffect_ranges heff3 hgz_blk.choose_spec.1 hgz_ne_err
      hgz_not_msg (fun _ => rfl) (h.base.prog_tags_eq ▸ fieldLayout_gzFile_s_next) (by decide)
      (fun r hr _ => by simp only [List.mem_singleton] at hr; subst hr; rw [sizeofTy_ptr]; dsimp only; decide)
  have hinv3 : GzStateInv prog.tags gEnv m3 (if true then { gw with msg? := none } else gw) := by
    refine gzStateInv_of_gz_mut (clearMsg := true) (wantN := want) (past' := past) (skip' := skip) (err' := 0)
      (xHaveN := xHave) (xPos' := xPos)
      h hlib hinv0 hfresh (heff3.congr_freed fun _ => by simp) rfl
      (fun r hr => by simp only [List.mem_singleton] at hr; subst hr; rfl) hdisj
      (by unfold readNatField?; rw [hpr_e "want" _ (by gz_schema_field_tac) (by decide)]; exact f4)
      (by unfold readIntField?; rw [hpr_e "past" _ (by gz_schema_field_tac) (by decide)]; exact f7)
      (by unfold readIntField?; rw [hpr_e "skip" _ (by gz_schema_field_tac) (by decide)]; exact f10)
      he3
      (by unfold readNatField?; rw [hxh]; exact f12)
      (by unfold readIntField?; rw [hxp]; exact f13)
      (fun _ => ⟨eof, by unfold readIntField?; rw [hpr_e "eof" _ (by gz_schema_field_tac) (by decide)]; exact j4,
        Or.inr j4⟩)
      hmsg3 b3 b4 (fun sz0 hs0 => by rw [f3] at hs0; cases hs0; exact b5) ⟨b6, b7, b8, b9, fun hm => by
        rw [hmode] at hm; cases hm⟩
      (fun hs0 => by
        rw [f3] at hs0; cases hs0
        exact ⟨(hsz0 rfl).2.2.2.1, by
          unfold readNatField?
          rw [hst_e "avail_in" _ (by gz_schema_field_tac)]
          exact (hsz0 rfl).2.2.2.2.2.1⟩)
      (fun sz0 hs0 hpos _ => ?_)
      (fun _ _ _ hmw => by rw [hmode] at hmw; cases hmw)
    rw [f3] at hs0; cases hs0
    obtain ⟨_, _, outBid0, _, _, outBlk0, _, hout0, _, _, _, _, _, _, _, hob0, _, _, _, _, _, _, _, _, _, _, hcx⟩ :=
      hread0 ⟨hpos, rfl⟩
    obtain ⟨hle, hcx2⟩ := hcx rfl
    refine ⟨Or.inl (fun r hr => by simp only [List.mem_singleton] at hr; subst hr; dsimp only; decide), hle, ?_⟩
    rcases hcx2 with h0 | ⟨xOff, hnx, hxo, hby⟩
    · exact Or.inl h0
    · refine Or.inr fun outBid outBlk ho hob => ?_
      rw [hout0] at ho; cases ho; rw [hob0] at hob; cases hob
      exact ⟨xOff, by rw [hxn]; exact hnx, hxo, hby⟩
  refine ⟨hinv3, ?_, fun fld fd hf hl => hpr_e fld fd hf (Or.inr hl), fun fld fd hf => hst_e fld fd hf⟩
  unfold readIntField?; rw [hpr_e "mode" _ (by gz_schema_field_tac) (by decide)]; exact hmode

end Zlib.Proof.GzreadPub

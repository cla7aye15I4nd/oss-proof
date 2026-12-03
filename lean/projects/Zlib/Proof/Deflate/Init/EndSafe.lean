import Zlib.Proof.Deflate.Init.End

/-!
# `deflateEnd`: public API safety (`Zlib.Proof.DeflateInitEndSafe`)
-/

namespace Zlib.Proof

open C99 Machine C99.Sem C99.Proof VCGen Zlib.Spec Zlib.Deflate

set_option maxRecDepth 200000
set_option maxHeartbeats 1600000

private theorem nodup_append_disj_aux_de {α : Type _} {l₁ l₂ : List α}
    (h : (l₁ ++ l₂).Nodup) : l₁.Nodup ∧ l₂.Nodup ∧ ∀ x, x ∈ l₁ → x ∉ l₂ := by
  induction l₁ with
  | nil => simp_all
  | cons a t ih =>
    simp only [List.cons_append, List.nodup_cons, List.mem_append, not_or] at h
    rcases h with ⟨⟨hna1, hna2⟩, htail⟩
    obtain ⟨ht1, ht2, hdisj⟩ := ih htail
    refine ⟨List.nodup_cons.mpr ⟨hna1, ht1⟩, ht2, fun x hx => ?_⟩
    rcases List.mem_cons.mp hx with rfl | hxt
    · exact hna2
    · exact hdisj x hxt


private theorem nodup_append_of_disj_aux_de {α : Type _} {l₁ l₂ : List α}
    (h1 : l₁.Nodup) (h2 : l₂.Nodup) (hd : ∀ x, x ∈ l₁ → x ∉ l₂) :
    (l₁ ++ l₂).Nodup := by
  induction l₁ with
  | nil => simpa using h2
  | cons a t ih =>
    rw [List.nodup_cons] at h1
    simp only [List.cons_append, List.nodup_cons, List.mem_append, not_or]
    exact ⟨⟨h1.1, hd a (.head _)⟩, ih h1.2 (fun x hx => hd x (.tail _ hx))⟩


private theorem stream_ne_errno_aux_de {prog : Prog} {gEnv : Env} {m0 m : Mem} {os0 os : OSState}
    {v : ClientView} {owned : BlockSet} {p : (BlockId × Int64) × StreamWit}
    (hInv : ZlibInv prog gEnv m0 os0 v owned m os)
    (hp_inv : StreamStateInv prog.tags gEnv m p.1 p.2.kind p.2) : p.1.1 ≠ os.errnoBlk := by
  rcases p with ⟨⟨pb, poff⟩, pw⟩
  dsimp only at hp_inv ⊢
  intro heq; subst heq
  have hst_f := hp_inv.state_eq
  obtain ⟨eblk, heb, hesz, _, _, _⟩ := hInv.toBaseInv.errnoValid
  unfold readField? at hst_f
  rw [hInv.2.1.prog_tags_eq, fieldLayout_z_stream_s_state, ← hInv.2.1.prog_tags_eq] at hst_f
  unfold Sem.readVal at hst_f
  have hrb : ∀ o : Int64, m.readBytes os.errnoBlk o 8 = none := fun o => by
    unfold Mem.readBytes; rw [heb]; dsimp only [bind, Option.bind]
    have hbad : Mem.inBounds eblk o 8 = false := by
      unfold Mem.inBounds; rw [hesz]; simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega
    rw [hbad]; rfl
  simp only [CTy.unqual, heb, hrb, guard, pure, Pure.pure, failure, Alternative.failure, bind, Option.bind] at hst_f
  split at hst_f <;> cases hst_f


private theorem mem_flatMap_filter_ne_de {α β : Type _} [DecidableEq α]
    {f : α → List β} {l : List α} {p : α → Bool} {x : β}
    (h : x ∈ (l.filter p).flatMap f) : x ∈ l.flatMap f := by
  rw [List.mem_flatMap] at h ⊢
  rcases h with ⟨a, ha, hx⟩
  exact ⟨a, (List.mem_filter.mp ha).1, hx⟩


private theorem nodup_flatMap_filter_de {α β : Type _}
    {f : α → List β} {l : List α} (p : α → Bool)
    (h : (l.flatMap f).Nodup) : ((l.filter p).flatMap f).Nodup := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.flatMap_cons] at h
    obtain ⟨ha, ht, hdisj⟩ := nodup_append_disj_aux_de h
    simp only [List.filter_cons]
    cases hp : p a
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact ih ht
    · simp only [↓reduceIte, List.flatMap_cons]
      refine nodup_append_of_disj_aux_de ha (ih ht) (fun x hxa hxt => ?_)
      rw [List.mem_flatMap] at hxt
      rcases hxt with ⟨b, hb, hxb⟩
      exact hdisj x hxa (List.mem_flatMap.mpr ⟨b, (List.mem_filter.mp hb).1, hxb⟩)

private theorem stream_owned_disj_de {streamWits : List ((BlockId × Int64) × StreamWit)}
    {key : BlockId × Int64} {iw : DeflateWitness}
    (hnd_sflat : (streamWits.flatMap (fun p => p.2.ownedList)).Nodup)
    (hsw0_mem : (key, .deflate iw) ∈ streamWits) :
    ∀ p ∈ streamWits, p.1 ≠ key → ∀ y ∈ p.2.ownedList, y ∉ iw.ownedList := by
  intro p hp hne
  have hp_ne : p ≠ (key, .deflate iw) := fun heq => hne (congrArg Prod.fst heq)
  induction streamWits with
  | nil => cases hp
  | cons hd tl ih =>
    rw [List.flatMap_cons] at hnd_sflat
    obtain ⟨_, hnd_tl, hd_disj⟩ := nodup_append_disj_aux_de hnd_sflat
    rcases List.mem_cons.mp hp with rfl | hpt <;> rcases List.mem_cons.mp hsw0_mem with h0hd | h0tl
    · exact False.elim (hp_ne h0hd.symm)
    · intro y hy hy_iw; exact hd_disj y hy (List.mem_flatMap.mpr ⟨(key, .deflate iw), h0tl, hy_iw⟩)
    · subst h0hd; intro y hy hy_iw; exact hd_disj y hy_iw (List.mem_flatMap.mpr ⟨p, hpt, hy⟩)
    · exact ih hnd_tl h0tl hpt

theorem deflateStateInv_unique_de {tags : TypeEnv} {gEnv : Env} {m : Mem} {strmPtr : Val}
    {dw1 dw2 : DeflateWitness}
    (h1 : DeflateStateInv tags gEnv m strmPtr dw1)
    (h2 : DeflateStateInv tags gEnv m strmPtr dw2) : dw1 = dw2 := by
  rcases h1.1 with ⟨_, _, hst1, _, _, _, _, _, _, _, _, _,
    ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hwin1, _, hprev1, _, _, _,
      ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hhead1, _⟩, _⟩,
    ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hpbuf1, _⟩, _⟩
  rcases h2.1 with ⟨_, _, hst2, _, _, _, _, _, _, _, _, _,
    ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hwin2, _, hprev2, _, _, _,
      ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hhead2, _⟩, _⟩,
    ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hpbuf2, _⟩, _⟩
  rw [hst1] at hst2; injection hst2 with hst_p; injection hst_p with hst_eq
  rw [← hst_eq] at hwin2 hprev2 hhead2 hpbuf2
  rw [hwin1] at hwin2; injection hwin2 with hwin_p; injection hwin_p with hwin_eq
  rw [hprev1] at hprev2; injection hprev2 with hprev_p; injection hprev_p with hprev_eq
  rw [hhead1] at hhead2; injection hhead2 with hhead_p; injection hhead_p with hhead_eq
  rw [hpbuf1] at hpbuf2; injection hpbuf2 with hpbuf_p; injection hpbuf_p with hpbuf_eq
  cases dw1; cases dw2
  simp only at hst_eq hwin_eq hprev_eq hhead_eq hpbuf_eq
  subst hst_eq; subst hwin_eq; subst hprev_eq; subst hhead_eq; subst hpbuf_eq; rfl

theorem ZlibInv.remove_deflate_stream
    {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {v : ClientView} {owned : BlockSet} {m m' : Mem} {os : OSState}
    {sb : BlockId} {soff : Int64} {iw : DeflateWitness}
    (hInv : ZlibInv prog gEnv m0 os0 v owned m os)
    (hhas : ((sb, soff), .deflate) ∈ v.streams)
    (hsb_tc : TypedCell prog.tags m (.ptr sb soff) (.structTy "z_stream_s"))
    (hsb_not_own : ¬ owned sb)
    (hiw_inv : DeflateStateInv prog.tags gEnv m (.ptr sb soff) iw)
    (heff : LocalEffect m m' os os [(sb, soff.toInt.toNat, soff.toInt.toNat + 112)] (fun _ => False) (fun _ => False) (fun b => b ∈ iw.ownedList)) :
    ∃ owned',
      (∀ b, owned' b → owned b) ∧
      (∀ b, owned b → m'.blocks b = none ∨ owned' b) ∧
      OwnedFresh m owned owned' ∧
      ZlibInv prog gEnv m0 os0 (v.removeStream (.ptr sb soff)) owned' m' os := by
  obtain ⟨streamWits, gzWits, sw0, hms, hmg, hnd_v, hnd_all, hown, hst, hgz,
    hsw0_mem, hsw0_kind, hsw0_inv, _, hsw0_own, hsw0_fresh⟩ := hInv.lookup_stream hhas
  have hnd_sw_fst : (streamWits.map Prod.fst).Nodup := by
    have heq : streamWits.map Prod.fst = v.streams.map Prod.fst := by rw [← hms, List.map_map]; rfl
    rw [heq]; exact hnd_v.1
  obtain ⟨hnd_sflat, hnd_gflat, hdisj_sg⟩ := nodup_append_disj_aux_de hnd_all
  have hsw0_eq : sw0 = .deflate iw := by
    cases sw0 with
    | inflate _ | inflateBack _ => cases hsw0_kind
    | deflate iw0 =>
      dsimp only [StreamStateInv] at hsw0_inv
      have := deflateStateInv_unique_de hsw0_inv.1 hiw_inv
      subst this; rfl
  subst hsw0_eq
  let streamWits' := streamWits.filter (fun p => p.1 != (sb, soff))
  let v' := v.removeStream (.ptr sb soff)
  let owned' : BlockSet := fun b => b ∈ allOwnedList streamWits' gzWits
  have hms' : streamWits'.map (fun p => (p.1, p.2.kind)) = v'.streams := by
    simp only [streamWits', v', ClientView.removeStream, ← hms]
    have aux : ∀ (l : List ((BlockId × Int64) × StreamWit)),
        (l.filter (fun p => p.1 != (sb, soff))).map (fun p => (p.1, p.2.kind)) =
        (l.map (fun p => (p.1, p.2.kind))).filter (fun x => x.1 != (sb, soff)) := by
      intro l; induction l with
      | nil => rfl
      | cons p tl ih =>
        simp only [List.filter_cons, List.map_cons]
        cases (p.1 != (sb, soff)) <;> simp only [Bool.false_eq_true, ↓reduceIte, List.map_cons, ih]
    exact aux streamWits
  have hnd_v' : StreamsDisjoint v' := hnd_v.removeStream
  have hnd_sflat' : (streamWits'.flatMap (fun p => p.2.ownedList)).Nodup :=
    nodup_flatMap_filter_de (fun p => p.1 != (sb, soff)) hnd_sflat
  have hnd_all' : (allOwnedList streamWits' gzWits).Nodup :=
    nodup_append_of_disj_aux_de hnd_sflat' hnd_gflat
      (fun x hx1 hx2 => hdisj_sg x (mem_flatMap_filter_ne_de hx1) hx2)
  have hown'_sub : ∀ b, owned' b → owned b := by
    intro b hb
    apply (hown b).mpr
    simp only [owned', allOwnedList, List.mem_append] at hb ⊢
    exact hb.imp mem_flatMap_filter_ne_de id
  rcases hsb_tc with ⟨_, _, sblk0, hpeq0, hsblk0, hsperm0, hsib0, _⟩
  cases hpeq0
  have hsoff0 : 0 ≤ soff.toInt := (inBounds_iff.mp hsib0).1
  have hm0_ok : ∀ b, (m0.blocks b).isSome = true → b ≠ os0.errnoBlk →
      ¬ TouchesBlock [(sb, soff.toInt.toNat, soff.toInt.toNat + 112)] b ∧ ¬ False ∧ b ∉ iw.ownedList := by
    intro b hm0b hne
    have hne_sb : b ≠ sb := hInv.m0_blocks_disjoint_of_writable hsblk0 hsperm0 b hm0b hne
    refine ⟨by rintro ⟨r, hr, hrb⟩; simp at hr; subst hr; exact hne_sb hrb.symm, id, fun hmem => ?_⟩
    have hf := (hsw0_fresh b hmem).1
    cases h0 : m0.blocks b <;> simp [h0] at hm0b hf
  have hroG : ∀ b blk, m.blocks b = some blk → blk.kind = .global → blk.perm = .ro →
      m'.blocks b = m.blocks b := by
    intro b blk hbm hgl hro
    have hne_sb : b ≠ sb := fun heq => by subst heq; rw [hsblk0] at hbm; cases hbm; rw [hsperm0] at hro; cases hro
    have hnot_iw : b ∉ iw.ownedList := fun hm => by
      obtain ⟨_, hhb, hhk, _⟩ := hiw_inv.owned_heap b hm
      rw [hbm] at hhb; cases hhb; rw [hgl] at hhk; cases hhk
    exact heff.2.2.1 b (by simp [hbm])
      (by rintro ⟨r, hr, hrb⟩; simp at hr; subst hr; exact hne_sb hrb.symm) id hnot_iw
  have hdisj_other := stream_owned_disj_de hnd_sflat hsw0_mem
  have hsw_old : ∀ p ∈ streamWits, StreamStateInv prog.tags gEnv m p.1 p.2.kind p.2 ∧ p.1.1 ∉ p.2.ownedList :=
    fun p hp => ⟨(hst p hp).1, fun hm => (hst p hp).2.1 ((hown p.1.1).mpr (mem_allOwnedList_of_stream hp hm))⟩
  have hsw_off0 : ∀ p ∈ streamWits, 0 ≤ p.1.2.toInt := fun p hp =>
    hnd_v.2.1 (p.1, p.2.kind) (hms ▸ List.mem_map.mpr ⟨p, hp, rfl⟩)
  have ⟨⟨hunt_sw, hunt_gz⟩, hunt_gzb⟩ := LocalEffect_to_ZlibInv_untouched_others_range'
    (owned' := owned') (zStreamLayoutOK_of_init hInv.toAllProps) (LocalEffect.to_osLocalEffect heff)
    hsw_old hsw_off0 hgz hroG
    (fun p => p.1 ≠ (sb, soff)) (fun _ => True)
    (fun p hp hne_p => by
      obtain ⟨hp_inv, hp_not_own, hp_not_win⟩ := hst p hp
      have hp_in_v : (p.1, p.2.kind) ∈ v.streams := hms ▸ List.mem_map.mpr ⟨p, hp, rfl⟩
      have hp_ne_err : p.1.1 ≠ os.errnoBlk := stream_ne_errno_aux_de hInv hp_inv
      have hpo0 : 0 ≤ p.1.2.toInt := hsw_off0 p hp
      have hsep_p := hnd_v.2.2 ((sb, soff), .deflate) hhas (p.1, p.2.kind) hp_in_v (Ne.symm hne_p)
      refine ⟨⟨by
          intro r hr hrb; simp only [List.mem_singleton] at hr; subst hr; dsimp only at hrb ⊢
          simp only [SeparatedSlices, DisjointByteRanges] at hsep_p
          rcases hsep_p with h | h | h | h | h
          · omega
          · omega
          · exact False.elim (h hrb)
          · exact Or.inl (by omega)
          · exact Or.inr (by omega),
        id, fun hm => hp_not_own (hsw0_own _ hm), hp_ne_err, fun _ => rfl⟩,
        fun y hy => ⟨by
            rintro ⟨r, hr, hrb⟩; simp at hr; subst hr; dsimp only at hrb; subst hrb
            exact hsb_not_own ((hown sb).mpr (mem_allOwnedList_of_stream hp hy)),
          id, hdisj_other p hp hne_p y hy,
          fun heq => (hInv.owned_heap_not_m0 ((hown y).mpr (mem_allOwnedList_of_stream hp hy))).2.2
            (heq.trans hInv.toBaseInv.errnoBlkEq),
          fun _ => rfl⟩,
        fun ibw heq => ⟨fun hm => hp_not_win ibw heq (hsw0_own _ hm), fun _ => rfl,
          fun ho' => hp_not_win ibw heq (hown'_sub _ ho')⟩,
        fun ho' => hp_not_own (hown'_sub _ ho')⟩)
    (fun gw hgw _ y hy => ⟨by
        rintro ⟨r, hr, hrb⟩; simp at hr; subst hr; dsimp only at hrb; subst hrb
        exact hsb_not_own ((hown sb).mpr (mem_allOwnedList_of_gz hgw hy)),
      id,
      fun hy_iw => hdisj_sg y (List.mem_flatMap.mpr ⟨((sb, soff), .deflate iw), hsw0_mem, hy_iw⟩)
        (List.mem_flatMap.mpr ⟨gw, hgw, hy⟩),
      fun heq => (hInv.owned_heap_not_m0 ((hown y).mpr (mem_allOwnedList_of_gz hgw hy))).2.2
        (heq.trans hInv.toBaseInv.errnoBlkEq),
      fun _ => rfl⟩)
  have hsw_inv' : ∀ p' ∈ streamWits',
      StreamStateInv prog.tags gEnv m' p'.1 p'.2.kind p'.2 ∧ ¬ owned' p'.1.1 ∧
      (∀ ibw, p'.2 = .inflateBack ibw → ¬ owned' ibw.winBid) := by
    intro p' hp'
    obtain ⟨hm, hne⟩ := List.mem_filter.mp hp'
    exact hunt_sw p' hm (by simpa [bne_iff_ne] using hne)
  have retained : ∀ b, owned b → m'.blocks b = none ∨ owned' b := by
    intro b hb
    apply owned_after_remove_stream hnd_sw_fst hsw0_mem _ ((hown b).mp hb)
    intro x hx
    exact (heff.2.2.2.2.1 x hx).choose_spec.2.2
  exact ⟨owned', hown'_sub, retained, fun _ hb => Or.inl (hown'_sub _ hb),
    LocalEffect_to_ZlibInv hInv heff hm0_ok streamWits' gzWits hms' hmg hnd_v' hnd_all'
      (fun _ => Iff.rfl) hsw_inv' (fun gw hgw => hunt_gz gw hgw trivial)
      (fun gw hgw => hInv.gzSafe_of_blocks hmg hgw (hunt_gzb gw hgw trivial _ (by simp [GzWitness.ownedList])) (congrArg OSState.strerrorBlk heff.2.1))
      (fun gw hgw => hInv.gzRest_of_blocks hmg hgw (hunt_gzb gw hgw trivial _ (by simp [GzWitness.ownedList]))) (noNewStreams (fun x hx => by
        have hx' : x ∈ (v.removeStream (.ptr sb soff)).streams := hx
        simp only [ClientView.removeStream, List.mem_filter] at hx'
        exact hx'.1))
      (Or.inl (errno_fp_single (mb := fun _ => False) (hInv.stream_ne_errno hhas) id))⟩


/-- End-to-end public API safety (`ContractSafe`) for `Zlib.Deflate.deflateEnd_contract`. -/
theorem deflateEnd_safe {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {userWrite : BlockSet} {userExt : ExtHandler}
    (h : InitLibzAllProps prog gEnv m0 os0) :
    Zlib.Spec.ContractSafe prog gEnv (Zlib.Spec.zlibExt userExt)
      (ZlibInv prog gEnv m0 os0) userWrite Zlib.Deflate.deflateEnd_contract := by
  refine (deflateEndCoreSpec h userExt).to_contractSafe_inv
    rfl ⟨rfl, rfl⟩ h.prog_fnProtos_deflateEnd rfl
    (fun p hp => by simp [deflateTU_fn_deflateEnd] at hp; subst hp; simp [IsSimpleParamTy, CTy.unqual])
    (fun _ _ _ _ hInv hv => hInv.empty_owned hv)
    (fun v owned m os args hInv hcp hawt => ?_)
    (fun v owned m os args ret m' os' hInv hcp hawt hpo => ?_)
  · obtain ⟨strm, rfl, _⟩ := argsWellTyped_1 hawt
    rcases hcp with rfl | ⟨⟨sb, so, rfl, hhas⟩, htc, hdisj⟩
    · exact Or.inl ⟨hInv.toLibGlobalsOk, rfl⟩
    obtain ⟨_, _, sw, _, _, _, _, _, _, _, _, hk, hsw_inv, hnot_sb, hsw_own, hfr⟩ := hInv.lookup_stream hhas
    cases sw with
    | inflate _ | inflateBack _ => cases hk
    | deflate dw =>
      exact Or.inr ⟨hInv.toLibGlobalsOk, .ptr sb so, sb, so, dw, rfl, rfl, htc, hsw_inv.1,
        fun hm => hnot_sb (hsw_own sb hm), hfr⟩
  · obtain ⟨strm, rfl, _⟩ := argsWellTyped_1 hawt
    rcases hpo with ⟨ha, hos_eq, _, ⟨r, rfl, hr⟩, hmu⟩ | ⟨⟨hos_eq, _, strm1, sb1, soff1, dw1, r, hargs1, hsp1, _,
      rfl, hr, _⟩, sbF, soffF, dwF, hargsF, hinvF, heff⟩
    · subst os'
      have hrm2_bv : r = BitVec.ofInt 32 (-2) :=
        BitVec.eq_of_toInt_eq (by dsimp only [IntKind.bits] at *; rw [hr]; decide)
      subst hrm2_bv
      refine ⟨.int .i32 _, C99.Proof.castVal_int_self m' .i32 _,
        [], (fun _ => False), (fun _ => False), (fun _ => False), owned, v,
        LocalEffect.to_osLocalEffect (LocalEffect.of_roExt (MemUnchanged.roExt hmu)),
        (fun b _ htm => by
          rcases htm with h' | h' | h'
          · exact False.elim (touchesBlock_nil b h')
          · exact False.elim h'
          · exact False.elim h'),
        (fun _ h' => False.elim h'), (fun _ ho => Or.inl ho),
        by simp [Zlib.Deflate.deflateEnd_contract]; exact fun empty b hb => (hInv.empty_owned empty b hb).elim,
        hInv.roExt (MemUnchanged.roExt hmu),
        fun _ => ⟨(fun _ h => by cases h), (fun _ h => h.elim), (fun _ h => h.elim)⟩⟩
    subst os'
    injection hargs1 with ha1; subst ha1; subst hsp1
    injection hargsF with haF; injection haF with e1 e2; subst e1 e2
    rcases hcp with hbad | ⟨⟨sb', so', hzp, hhas⟩, htc0, hdisj0⟩
    · cases hbad
    injection hzp with h1 h2; subst h1 h2
    have hsb_not_own : ¬ owned sb1 := hdisj0 sb1 rfl
    have hso0 : 0 ≤ soff1.toInt := by
      rcases htc0 with ⟨_, _, _, hpt, _, _, hin, _⟩; cases hpt; exact (inBounds_iff.mp hin).1
    obtain ⟨_, _, sw, _, _, _, _, _, _, _, _, hk, hsw_inv, _, hsw_own, _⟩ := hInv.lookup_stream hhas
    cases sw with
    | inflate _ | inflateBack _ => cases hk
    | deflate dw0 =>
      have := deflateStateInv_unique_de hinvF hsw_inv.1; subst this
      have heff0 : LocalEffect m m' os os [(sb1, soff1.toInt.toNat, soff1.toInt.toNat + 112)] (fun _ => False) (fun _ => False)
          (fun b => b ∈ dwF.ownedList) := by simpa using heff
      obtain ⟨owned', _, retained, hownf, hInv'⟩ := ZlibInv.remove_deflate_stream hInv hhas htc0 hsb_not_own hinvF heff0
      have released : ReleasedOnLastClose owned m' (v.removeStream (.ptr sb1 soff1)) :=
        fun empty b hb => (retained b hb).resolve_right (hInv'.empty_owned empty b)
      refine ⟨.int .i32 r, C99.Proof.castVal_int_self m' .i32 r,
        [(sb1, soff1.toInt.toNat, soff1.toInt.toNat + 112)], (fun _ => False), (fun _ => False), (fun b => b ∈ dwF.ownedList),
        owned', v.removeStream (.ptr sb1 soff1), LocalEffect.to_osLocalEffect heff0, ?_,
        (fun _ h => False.elim h), hownf, ?_, hInv',
        fun _ => ⟨fun rg hrg => by simp only [List.mem_singleton] at hrg; subst hrg; exact Or.inl ⟨sb1, soff1, rfl, hso0, rfl, rfl, rfl⟩,
          (fun _ h => h.elim), fun b hb => hsw_own b hb⟩⟩
      · intro b _ htm
        rcases htm with ⟨rg, hrg, hrb⟩ | h' | hf
        · simp at hrg; subst hrg; subst hrb; exact Or.inr (Or.inr (Or.inl ⟨.ptr sb1 soff1, .head _, rfl⟩))
        · exact False.elim h'
        · exact Or.inl (hsw_own b hf)
      · rcases hr with ok | dataError
        · have hv : r = 0 := BitVec.eq_of_toInt_eq (by rw [ok]; decide)
          subst r
          exact ⟨rfl, released⟩
        · have hv : r = BitVec.ofInt 32 (-3) := BitVec.eq_of_toInt_eq (by rw [dataError]; decide)
          subst r
          exact ⟨rfl, released⟩

end Zlib.Proof

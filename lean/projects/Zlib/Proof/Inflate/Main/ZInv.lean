import Zlib.Proof.Inflate.Auxiliary

/-!
# `Zlib.Proof.InflateMainZInv` — `ZlibInv` after one `inflate()` call

`ZlibInv.inflate_step`: the generalisation of `ZlibInv.update_inflate_stream_alloc` to an effect
that also writes the stream struct `sb` and caller blocks `W` (output buffer, header blocks):
`W` blocks are writable, not library-owned and not stream structs.
-/

namespace Zlib.Proof.InflateMain

open C99 Machine C99.Sem C99.Proof VCGen Zlib.Spec Zlib.Inflate Zlib.Proof

set_option maxRecDepth 200000

private theorem nodup_append_disj_aux_zi {α : Type _} {l₁ l₂ : List α}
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

private theorem nodup_append_of_disj_aux_zi {α : Type _} {l₁ l₂ : List α}
    (h1 : l₁.Nodup) (h2 : l₂.Nodup) (hd : ∀ x, x ∈ l₁ → x ∉ l₂) :
    (l₁ ++ l₂).Nodup := by
  induction l₁ with
  | nil => simpa using h2
  | cons a t ih =>
    rw [List.nodup_cons] at h1
    simp only [List.cons_append, List.nodup_cons, List.mem_append, not_or]
    exact ⟨⟨h1.1, hd a (.head _)⟩, ih h1.2 (fun x hx => hd x (.tail _ hx))⟩

private theorem eq_of_nodup_map_fst_aux_zi {α β : Type _} {l : List (α × β)}
    (hnd : (l.map Prod.fst).Nodup) {p1 p2 : α × β}
    (h1 : p1 ∈ l) (h2 : p2 ∈ l) (heq : p1.1 = p2.1) : p1 = p2 := by
  induction l with
  | nil => cases h1
  | cons hd tl ih =>
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnd
    rcases List.mem_cons.mp h1 with rfl | h1t <;> rcases List.mem_cons.mp h2 with rfl | h2t
    · rfl
    · exact False.elim (hnd.1 ⟨p2, h2t, heq.symm⟩)
    · exact False.elim (hnd.1 ⟨p1, h1t, heq⟩)
    · exact ih hnd.2 h1t h2t

private theorem stream_ne_errno_aux_zi {prog : Prog} {gEnv : Env} {m0 m : Mem} {os0 os : OSState}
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

private theorem stream_owned_disj_aux_zi {streamWits : List ((BlockId × Int64) × StreamWit)}
    {key : BlockId × Int64} {iw : InflateWitness}
    (hnd_sflat : (streamWits.flatMap (fun p => p.2.ownedList)).Nodup)
    (hsw0_mem : (key, .inflate iw) ∈ streamWits) :
    ∀ p ∈ streamWits, p.1 ≠ key → ∀ y ∈ p.2.ownedList, y ∉ iw.ownedList := by
  intro p hp hne
  have hp_ne : p ≠ (key, .inflate iw) := fun heq => hne (congrArg Prod.fst heq)
  induction streamWits with
  | nil => cases hp
  | cons hd tl ih =>
    rw [List.flatMap_cons] at hnd_sflat
    obtain ⟨_, hnd_tl, hd_disj⟩ := nodup_append_disj_aux_zi hnd_sflat
    rcases List.mem_cons.mp hp with rfl | hpt <;> rcases List.mem_cons.mp hsw0_mem with h0hd | h0tl
    · exact False.elim (hp_ne h0hd.symm)
    · intro y hy hy_iw; exact hd_disj y hy (List.mem_flatMap.mpr ⟨(key, .inflate iw), h0tl, hy_iw⟩)
    · subst h0hd; intro y hy hy_iw; exact hd_disj y hy_iw (List.mem_flatMap.mpr ⟨p, hpt, hy⟩)
    · exact ih hnd_tl h0tl hpt

private theorem mem_flatMap_filter_ne_zi {α β : Type _} [DecidableEq α]
    {f : α → List β} {l : List α} {p : α → Bool} {x : β}
    (h : x ∈ (l.filter p).flatMap f) : x ∈ l.flatMap f := by
  rw [List.mem_flatMap] at h ⊢
  rcases h with ⟨a, ha, hx⟩
  exact ⟨a, (List.mem_filter.mp ha).1, hx⟩

private theorem nodup_flatMap_filter_zi {α β : Type _}
    {f : α → List β} {l : List α} (p : α → Bool)
    (h : (l.flatMap f).Nodup) : ((l.filter p).flatMap f).Nodup := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.flatMap_cons] at h
    obtain ⟨ha, ht, hdisj⟩ := nodup_append_disj_aux_zi h
    simp only [List.filter_cons]
    cases hp : p a
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact ih ht
    · simp only [↓reduceIte, List.flatMap_cons]
      refine nodup_append_of_disj_aux_zi ha (ih ht) (fun x hxa hxt => ?_)
      rw [List.mem_flatMap] at hxt
      rcases hxt with ⟨b, hb, hxb⟩
      exact hdisj x hxa (List.mem_flatMap.mpr ⟨b, (List.mem_filter.mp hb).1, hxb⟩)

private theorem nodup_flatMap_update_fresh_zi {α β : Type _}
    (f : α → List β) (g : α → α) (fresh : β → Prop)
    (l : List α)
    (hnd : (l.flatMap f).Nodup)
    (hfresh : ∀ x, fresh x → x ∉ l.flatMap f)
    (hupd : ∀ a ∈ l, (f (g a)).Nodup ∧ ∀ x ∈ f (g a), x ∈ f a ∨ fresh x)
    (huniq_fresh : ∀ a₁ a₂, a₁ ∈ l → a₂ ∈ l → ∀ x, x ∈ f (g a₁) → x ∈ f (g a₂) → fresh x → a₁ = a₂)
    (hl_nd : l.Nodup) :
    ((l.map g).flatMap f).Nodup ∧ ∀ x ∈ (l.map g).flatMap f, x ∈ l.flatMap f ∨ fresh x := by
  induction l with
  | nil => exact ⟨List.nodup_nil, fun _ h => by cases h⟩
  | cons a t ih =>
    rw [List.flatMap_cons] at hnd
    rw [List.nodup_cons] at hl_nd
    obtain ⟨hnd_a, hnd_t, hdisj⟩ := nodup_append_disj_aux_zi hnd
    obtain ⟨hnd_ga, hsub_ga⟩ := hupd a (.head _)
    obtain ⟨hnd_gt, hsub_gt⟩ := ih hnd_t
      (fun x hfx hxt => hfresh x hfx (List.mem_append_right _ hxt))
      (fun b hb => hupd b (.tail _ hb))
      (fun b1 b2 hb1 hb2 x hx1 hx2 hfx => huniq_fresh b1 b2 (.tail _ hb1) (.tail _ hb2) x hx1 hx2 hfx)
      hl_nd.2
    simp only [List.map_cons, List.flatMap_cons]
    refine ⟨nodup_append_of_disj_aux_zi hnd_ga hnd_gt (fun x hxa hxt => ?_), fun x hx => ?_⟩
    · rcases hsub_ga x hxa with hxa0 | hfx
      · rcases hsub_gt x hxt with hxt0 | hfx
        · exact hdisj x hxa0 hxt0
        · exact hfresh x hfx (List.mem_append_left _ hxa0)
      · rw [List.mem_flatMap] at hxt
        rcases hxt with ⟨b', hb', hxb'⟩
        rcases List.mem_map.mp hb' with ⟨b, hb, rfl⟩
        have heq := huniq_fresh a b (.head _) (.tail _ hb) x hxa hxb' hfx
        exact hl_nd.1 (heq ▸ hb)
    · rw [List.mem_append] at hx
      rcases hx with hxa | hxt
      · exact (hsub_ga x hxa).imp (List.mem_append_left _) id
      · exact (hsub_gt x hxt).imp (List.mem_append_right _) id

private theorem nodup_of_map_aux_zi {α β : Type _} (f : α → β) {l : List α}
    (h : (l.map f).Nodup) : l.Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons a t ih =>
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at h
    exact List.nodup_cons.mpr ⟨fun hat => h.1 ⟨a, hat, rfl⟩, ih h.2⟩

/-- `ZlibInv` update for an existing `inflate` stream that mutates `iw.ownedList` and optionally
allocates a brand-new window block `wb` (`iw.win? = none ∧ iw'.win? = some wb`). -/

theorem ZlibInv.inflate_step
    {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {v : ClientView} {owned : BlockSet} {m m' : Mem} {os : OSState}
    {sb : BlockId} {soff : Int64} {iw iw' : InflateWitness} {mr : List (BlockId × Nat × Nat)}
    {mb alloced : BlockId → Prop} {W : BlockId → Prop}
    (hInv : ZlibInv prog gEnv m0 os0 v owned m os)
    (hhas : ((sb, soff), .inflate) ∈ v.streams)
    (hsb_not_own : ¬ owned sb)
    (hsb_rw : ∃ blk, m.blocks sb = some blk ∧ blk.perm = .rw)
    (hiw_inv : InflateStateInv prog.tags gEnv m (.ptr sb soff) iw)
    (hiw'_inv : InflateStateInv prog.tags gEnv m' (.ptr sb soff) iw')
    (hst_eq : iw'.stBid = iw.stBid)
    (hwin_rel : iw'.win? = iw.win? ∨
      (iw.win? = none ∧ ∃ wb, iw'.win? = some wb ∧
        (m.blocks wb).isNone = true ∧ wb ≠ sb ∧ (m0.blocks wb).isNone = true ∧ wb ≠ os0.errnoBlk))
    (halloc_ok : ∀ b, alloced b →
      iw.win? = none ∧ iw'.win? = some b ∧ (m.blocks b).isNone = true ∧
      (m0.blocks b).isNone = true ∧ b ≠ os0.errnoBlk)
    (heff : LocalEffect m m' os os mr mb alloced (fun _ => False))
    (hpor : PreservesOutsideRange m m' sb soff 112)
    (htouch : ∀ b, (TouchesBlock mr b ∨ mb b) → b = sb ∨ b ∈ iw.ownedList ∨ W b)
    (hW : ∀ b, W b → ¬ owned b ∧ (∀ key k, (key, k) ∈ v.streams → b ≠ key.1) ∧
      ∃ blk, m.blocks b = some blk ∧ blk.perm = .rw)
    (hWerr : W os.errnoBlk → ErrnoReadable m' os) :
    ∃ owned',
      (∀ b, owned' b → owned b ∨ alloced b) ∧
      (∀ b, alloced b → owned' b) ∧
      OwnershipStep m m' owned owned' ∧
      ZlibInv prog gEnv m0 os0 v owned' m' os := by
  obtain ⟨streamWits, gzWits, sw0, hms, hmg, hnd_v, hnd_all, hown, hst, hgz,
    hsw0_mem, hsw0_kind, hsw0_inv, _, hsw0_own, hsw0_fresh⟩ := hInv.lookup_stream hhas
  have hnd_sw_fst : (streamWits.map Prod.fst).Nodup := by
    have heq : streamWits.map Prod.fst = v.streams.map Prod.fst := by rw [← hms, List.map_map]; rfl
    rw [heq]; exact hnd_v.1
  have hnd_sw : streamWits.Nodup := nodup_of_map_aux_zi Prod.fst hnd_sw_fst
  obtain ⟨hnd_sflat, hnd_gflat, hdisj_sg⟩ := nodup_append_disj_aux_zi hnd_all
  have hsw0_eq : sw0 = .inflate iw := by
    cases sw0 with
    | deflate _ | inflateBack _ => cases hsw0_kind
    | inflate iw0 =>
      dsimp only [StreamStateInv] at hsw0_inv
      have := hsw0_inv.toPreReset.unique hiw_inv.toPreReset
      subst this; rfl
  subst hsw0_eq
  let upd : (BlockId × Int64) × StreamWit → (BlockId × Int64) × StreamWit :=
    fun p => if p.1 = (sb, soff) then ((sb, soff), .inflate iw') else p
  let streamWits' := streamWits.map upd
  let owned' : BlockSet := fun b => b ∈ allOwnedList streamWits' gzWits
  let freshPred : BlockId → Prop := fun b => iw.win? = none ∧ iw'.win? = some b ∧ (m.blocks b).isNone = true
  have hfresh_not_own : ∀ b, freshPred b → ¬ owned b := by
    rintro b ⟨_, _, hnone⟩ ho
    have hex : ∃ blk, m.blocks b = some blk ∧ blk.kind = .heap ∧ blk.perm = .rw := by
      have hm := (hown b).mp ho
      simp only [allOwnedList, List.mem_append, List.mem_flatMap] at hm
      rcases hm with ⟨p, hp, hbp⟩ | ⟨gw, hgw, hbg⟩
      · exact (hst p hp).1.owned_heap b hbp
      · exact (hgz gw hgw).owned_heap b hbg
    obtain ⟨blk, hbm, _, _⟩ := hex
    rw [Option.isNone_iff_eq_none] at hnone
    rw [hbm] at hnone; cases hnone
  have hiw'_nd : iw'.ownedList.Nodup := by
    cases hwin' : iw'.win? with
    | none => simp [InflateWitness.ownedList, hwin']
    | some wb' => simp [InflateWitness.ownedList, hwin', Ne.symm (hiw'_inv.2.1 wb' hwin')]
  have hsub_iw' : ∀ x ∈ iw'.ownedList, x ∈ iw.ownedList ∨ freshPred x := by
    intro x hx
    simp only [InflateWitness.ownedList, List.mem_cons] at hx ⊢
    rcases hx with rfl | hxm
    · exact Or.inl (Or.inl hst_eq)
    · rcases hwin_rel with hweq | ⟨hwn, wb, hws, hnone, _⟩
      · exact Or.inl (Or.inr (by simpa [hweq] using hxm))
      · simp only [hws, Option.toList_some, List.mem_singleton] at hxm; subst hxm
        exact Or.inr ⟨hwn, hws, hnone⟩
  have hupd_props : ∀ p ∈ streamWits,
      ((upd p).2.ownedList).Nodup ∧ ∀ x ∈ (upd p).2.ownedList, x ∈ p.2.ownedList ∨ freshPred x := by
    intro p hp
    by_cases hpsb : p.1 = (sb, soff)
    · have hpeq := eq_of_nodup_map_fst_aux_zi hnd_sw_fst hp hsw0_mem hpsb
      subst hpeq; simp only [upd, ↓reduceIte, StreamWit.ownedList]
      exact ⟨hiw'_nd, hsub_iw'⟩
    · simp only [upd, hpsb, ↓reduceIte]
      have hnd_p : p.2.ownedList.Nodup := by
        clear hsw0_mem hms hst hnd_all hnd_sw_fst hdisj_sg hown hnd_sw
        induction streamWits with
        | nil => cases hp
        | cons a t ih =>
          rw [List.flatMap_cons] at hnd_sflat
          obtain ⟨ha, ht, _⟩ := nodup_append_disj_aux_zi hnd_sflat
          rcases List.mem_cons.mp hp with rfl | hpt
          · exact ha
          · exact ih ht hpt
      exact ⟨hnd_p, fun _ hx => Or.inl hx⟩
  obtain ⟨hnd_sflat', hsub_sflat'⟩ := nodup_flatMap_update_fresh_zi
    (fun p => p.2.ownedList) upd freshPred streamWits hnd_sflat
    (fun x hfx hmem => hfresh_not_own x hfx ((hown x).mpr (List.mem_append_left _ hmem)))
    hupd_props
    (fun a1 a2 ha1 ha2 x hx1 hx2 hfx => by
      have h1 : a1.1 = (sb, soff) := by
        by_cases hne : a1.1 = (sb, soff)
        · exact hne
        · simp only [upd, hne, ↓reduceIte] at hx1
          exact False.elim (hfresh_not_own x hfx ((hown x).mpr (List.mem_append_left _ (List.mem_flatMap.mpr ⟨a1, ha1, hx1⟩))))
      have h2 : a2.1 = (sb, soff) := by
        by_cases hne : a2.1 = (sb, soff)
        · exact hne
        · simp only [upd, hne, ↓reduceIte] at hx2
          exact False.elim (hfresh_not_own x hfx ((hown x).mpr (List.mem_append_left _ (List.mem_flatMap.mpr ⟨a2, ha2, hx2⟩))))
      exact eq_of_nodup_map_fst_aux_zi hnd_sw_fst ha1 ha2 (h1.trans h2.symm))
    hnd_sw
  have hnd_all' : (allOwnedList streamWits' gzWits).Nodup :=
    nodup_append_of_disj_aux_zi hnd_sflat' hnd_gflat fun x hx1 hx2 => by
      rcases hsub_sflat' x hx1 with hx0 | hfx
      · exact hdisj_sg x hx0 hx2
      · exact hfresh_not_own x hfx ((hown x).mpr (List.mem_append_right _ hx2))
  have hown'_sub_fresh : ∀ b, owned' b → owned b ∨ freshPred b := by
    intro b hb
    simp only [owned', allOwnedList, List.mem_append] at hb
    rcases hb with h1 | h2
    · exact (hsub_sflat' b h1).imp (fun h => (hown b).mpr (List.mem_append_left _ h)) id
    · exact Or.inl ((hown b).mpr (List.mem_append_right _ h2))
  have hown'_alloc : ∀ b, alloced b → owned' b := by
    intro b hab
    obtain ⟨_, hws, _⟩ := halloc_ok b hab
    simp only [owned', allOwnedList, List.mem_append, List.mem_flatMap]
    left
    refine ⟨((sb, soff), .inflate iw'), List.mem_map.mpr ⟨((sb, soff), .inflate iw), hsw0_mem, by simp [upd]⟩, ?_⟩
    simp [StreamWit.ownedList, InflateWitness.ownedList, hws]
  have hown'_sub_alloc : ∀ b, owned' b → owned b ∨ alloced b := by
    intro b hb
    rcases hown'_sub_fresh b hb with ho | ⟨hwn, hws, hnone⟩
    · exact Or.inl ho
    · obtain ⟨wblk, hwb', hwk', _⟩ := hiw'_inv.owned_heap b (by simp [InflateWitness.ownedList, hws])
      have hall := heff.2.2.2.2.2 b wblk (Option.isNone_iff_eq_none.mp hnone) hwb'
      rcases hall.2.2 with ⟨hgl, _⟩ | ⟨ha, _, _⟩
      · rw [hwk'] at hgl; cases hgl
      · exact Or.inr ha
  have hownf : OwnedFresh m owned owned' := fun b hb =>
    (hown'_sub_fresh b hb).imp id fun ⟨_, _, hnone⟩ => hnone
  have hms' : streamWits'.map (fun p => (p.1, p.2.kind)) = v.streams := by
    rw [← hms]
    have hmap_eq : ∀ (l : List ((BlockId × Int64) × StreamWit)),
        (∀ p ∈ l, p.1 = (sb, soff) → p = ((sb, soff), .inflate iw)) →
        (l.map upd).map (fun p => (p.1, p.2.kind)) = l.map (fun p => (p.1, p.2.kind)) := by
      intro l huniq
      induction l with
      | nil => rfl
      | cons p tl ih =>
        simp only [List.map_cons]
        rw [ih (fun q hq => huniq q (.tail _ hq))]
        by_cases hp : p.1 = (sb, soff)
        · rw [huniq p (.head _) hp]; simp [upd, StreamWit.kind]
        · simp [upd, hp]
    exact hmap_eq streamWits (fun p hp hpsb => eq_of_nodup_map_fst_aux_zi hnd_sw_fst hp hsw0_mem hpsb)
  have hnot_own'_of_some : ∀ b, (m.blocks b).isSome = true → ¬ owned b → ¬ owned' b := by
    intro b hsome hno ho'
    rcases hown'_sub_fresh b ho' with ho | ⟨_, _, hnone⟩
    · exact hno ho
    · rw [Option.isNone_iff_eq_none] at hnone; rw [hnone] at hsome; cases hsome
  have hm0_ok : ∀ b, (m0.blocks b).isSome = true → b ≠ os0.errnoBlk →
      ¬ TouchesBlock mr b ∧ ¬ mb b ∧ ¬ False := by
    intro b hm0b hne
    have key : ¬ (b = sb ∨ b ∈ iw.ownedList ∨ W b) := by
      rintro (heq | hmem | hw)
      · obtain ⟨blk, hbm, hperm⟩ := hsb_rw
        exact hInv.m0_blocks_disjoint_of_writable hbm hperm b hm0b hne heq
      · have hf := (hsw0_fresh b hmem).1
        cases h0 : m0.blocks b <;> simp [h0] at hm0b hf
      · obtain ⟨_, _, blk, hbm, hperm⟩ := hW b hw
        exact hInv.m0_blocks_disjoint_of_writable hbm hperm b hm0b hne rfl
    exact ⟨fun h => key (htouch b (Or.inl h)), fun h => key (htouch b (Or.inr h)), id⟩
  have hroG : ∀ b blk, m.blocks b = some blk → blk.kind = .global → blk.perm = .ro →
      m'.blocks b = m.blocks b := by
    intro b blk hbm hgl hro
    have key : ¬ (b = sb ∨ b ∈ iw.ownedList ∨ W b) := by
      rintro (heq | hm | hw)
      · obtain ⟨blk', hbm', hp'⟩ := hsb_rw
        rw [← heq, hbm] at hbm'; cases hbm'; rw [hro] at hp'; cases hp'
      · obtain ⟨_, hhb, hhk, _⟩ := hiw_inv.owned_heap b hm
        rw [hbm] at hhb; cases hhb; rw [hgl] at hhk; cases hhk
      · obtain ⟨_, _, blk', hbm', hp'⟩ := hW b hw
        rw [hbm] at hbm'; cases hbm'; rw [hro] at hp'; cases hp'
    exact heff.2.2.1 b (by simp [hbm]) (fun h => key (htouch b (Or.inl h)))
      (fun h => key (htouch b (Or.inr h))) id
  have hdisj_other := stream_owned_disj_aux_zi hnd_sflat hsw0_mem
  have hsw_old : ∀ p ∈ streamWits, StreamStateInv prog.tags gEnv m p.1 p.2.kind p.2 ∧ p.1.1 ∉ p.2.ownedList :=
    fun p hp => ⟨(hst p hp).1, fun hm => (hst p hp).2.1 ((hown p.1.1).mpr (mem_allOwnedList_of_stream hp hm))⟩
  have ⟨⟨hunt_sw, hunt_gz⟩, hunt_gzb⟩ := LocalEffect_to_ZlibInv_untouched_others'
    (owned' := owned') (LocalEffect.to_osLocalEffect heff) hsw_old hgz hroG
    (fun p => p.1.1 ≠ sb) (fun _ => True)
    (fun p hp hne_blk => by
      have hne_p : p.1 ≠ (sb, soff) := fun heq => hne_blk (congrArg Prod.fst heq)
      obtain ⟨hp_inv, hp_not_own, hp_not_win⟩ := hst p hp
      have hp_some : (m.blocks p.1.1).isSome = true := by
        have hst_f := hp_inv.state_eq
        have hp_ne_st : p.1.1 ≠ p.2.stBid := fun heq => hp_not_own (heq ▸ (hown p.2.stBid).mpr (mem_allOwnedList_of_stream hp p.2.stBid_mem_ownedList))
        obtain ⟨_, live⟩ := readField?_ptr_ne_some_blk hp_ne_st hst_f
        simp [live]
      have hp_ne_err : p.1.1 ≠ os.errnoBlk := stream_ne_errno_aux_zi hInv hp_inv
      have hp_in_v : (p.1, p.2.kind) ∈ v.streams := hms ▸ List.mem_map.mpr ⟨p, hp, rfl⟩
      have hp1 : ¬ (p.1.1 = sb ∨ p.1.1 ∈ iw.ownedList ∨ W p.1.1) := by
        rintro (h | h | h)
        · exact hne_blk h
        · exact hp_not_own (hsw0_own _ h)
        · exact (hW _ h).2.1 p.1 p.2.kind hp_in_v rfl
      have hy1 : ∀ y ∈ p.2.ownedList, ¬ (y = sb ∨ y ∈ iw.ownedList ∨ W y) := by
        intro y hy
        have hyo := (hown y).mpr (mem_allOwnedList_of_stream hp hy)
        rintro (h | h | h)
        · exact hsb_not_own (h ▸ hyo)
        · exact hdisj_other p hp hne_p y hy h
        · exact (hW y h).1 hyo
      refine ⟨⟨fun h => hp1 (htouch _ (Or.inl h)), fun h => hp1 (htouch _ (Or.inr h)), id, hp_ne_err,
          fun _ => rfl⟩,
        fun y hy => ⟨fun h => hy1 y hy (htouch _ (Or.inl h)), fun h => hy1 y hy (htouch _ (Or.inr h)), id,
          fun heq => by
            have hy_own := (hown y).mpr (mem_allOwnedList_of_stream hp hy)
            have hfr := hInv.owned_heap_not_m0 hy_own
            exact hfr.2.2 (heq.trans hInv.toBaseInv.errnoBlkEq),
          fun _ => rfl⟩,
        fun ibw heq => ⟨id, fun _ => rfl, ?_⟩,
        hnot_own'_of_some p.1.1 hp_some hp_not_own⟩
      · rcases p with ⟨pb, dw | iw_p | ibw'⟩
        · cases heq
        · cases heq
        · dsimp only at heq hp_inv; injection heq with heq_ibw; subst ibw'
          dsimp only [StreamStateInv, StreamWit.kind] at hp_inv
          rcases hp_inv.2.2.2.2.2.1 with ⟨_, _, wblk, hpeq_w, hwb, _⟩
          cases hpeq_w
          exact hnot_own'_of_some ibw.winBid (by simp [hwb]) (hp_not_win ibw rfl))
    (fun gw hgw _ y hy =>
      have hyo := (hown y).mpr (mem_allOwnedList_of_gz hgw hy)
      have hy1 : ¬ (y = sb ∨ y ∈ iw.ownedList ∨ W y) := by
        rintro (h | h | h)
        · exact hsb_not_own (h ▸ hyo)
        · exact hdisj_sg y (List.mem_flatMap.mpr ⟨((sb, soff), .inflate iw), hsw0_mem, h⟩)
            (List.mem_flatMap.mpr ⟨gw, hgw, hy⟩)
        · exact (hW y h).1 hyo
      ⟨fun h => hy1 (htouch _ (Or.inl h)), fun h => hy1 (htouch _ (Or.inr h)),
      id,
      fun heq => (hInv.owned_heap_not_m0 ((hown y).mpr (mem_allOwnedList_of_gz hgw hy))).2.2
        (heq.trans hInv.toBaseInv.errnoBlkEq),
      fun _ => rfl⟩)
  have hsw_inv' : ∀ p' ∈ streamWits',
      StreamStateInv prog.tags gEnv m' p'.1 p'.2.kind p'.2 ∧ ¬ owned' p'.1.1 ∧
      (∀ ibw, p'.2 = .inflateBack ibw → ¬ owned' ibw.winBid) := by
    intro p' hp'
    rcases List.mem_map.mp hp' with ⟨p, hp, rfl⟩
    by_cases hpsb : p.1 = (sb, soff)
    · simp only [upd, hpsb, ↓reduceIte, StreamStateInv, StreamWit.kind]
      refine ⟨hiw'_inv, ?_, fun _ h => by cases h⟩
      intro ho'
      rcases hown'_sub_fresh sb ho' with ho | ⟨_, hws, _⟩
      · exact hsb_not_own ho
      · rcases hwin_rel with hweq | ⟨_, wb, hws', _, hne_wb, _⟩
        · rw [hweq] at hws; exact hsb_not_own (hsw0_own sb (by simp [StreamWit.ownedList, InflateWitness.ownedList, hws]))
        · rw [hws'] at hws; injection hws with heq; exact hne_wb heq
    · simp only [upd, hpsb, ↓reduceIte]
      by_cases hblk : p.1.1 = sb
      · obtain ⟨hp_inv, hp_not_own, hp_not_win⟩ := hst p hp
        have hp_in_v : (p.1, p.2.kind) ∈ v.streams := hms ▸ List.mem_map.mpr ⟨p, hp, rfl⟩
        have hp0 : 0 ≤ p.1.2.toInt := hnd_v.2.1 _ hp_in_v
        have hsep := hnd_v.2.2 ((sb, soff), .inflate) hhas (p.1, p.2.kind) hp_in_v (Ne.symm hpsb)
        have hdisj : DisjointByteRanges sb soff 112 p.1.1 p.1.2 112 := by
          simp only [SeparatedSlices] at hsep
          rcases hsep with h1 | h1 | h1
          · omega
          · omega
          · exact h1
        have hp_some : (m.blocks p.1.1).isSome = true := hInv.stream_blk_some hp_in_v
        have hy1 : ∀ y ∈ p.2.ownedList, ¬ (y = sb ∨ y ∈ iw.ownedList ∨ W y) := by
          intro y hy
          have hyo := (hown y).mpr (mem_allOwnedList_of_stream hp hy)
          rintro (h | h | h)
          · exact hsb_not_own (h ▸ hyo)
          · exact hdisj_other p hp hpsb y hy h
          · exact (hW y h).1 hyo
        refine ⟨StreamStateInv.of_por (zStreamLayoutOK_of_init hInv.toAllProps)
            (LocalEffect.to_osLocalEffect heff) hpor hp_inv (hsw_old p hp).2 hp0 hblk hdisj
            (fun y hy => ⟨fun h => hy1 y hy (htouch _ (Or.inl h)), fun h => hy1 y hy (htouch _ (Or.inr h)), id,
              fun heq => (hInv.owned_heap_not_m0 ((hown y).mpr (mem_allOwnedList_of_stream hp hy))).2.2
                (heq.trans hInv.toBaseInv.errnoBlkEq),
              fun _ => rfl⟩)
            hroG (fun _ _ => ⟨id, fun _ => rfl⟩),
          hnot_own'_of_some p.1.1 hp_some hp_not_own,
          fun ibw heq => by
            rcases p with ⟨pb, dw | iw_p | ibw'⟩
            · cases heq
            · cases heq
            · dsimp only at heq hp_inv; injection heq with heq_ibw; subst ibw'
              dsimp only [StreamStateInv, StreamWit.kind] at hp_inv
              rcases hp_inv.2.2.2.2.2.1 with ⟨_, _, wblk, hpeq_w, hwb, _⟩
              cases hpeq_w
              exact hnot_own'_of_some ibw.winBid (by simp [hwb]) (hp_not_win ibw rfl)⟩
      · exact hunt_sw p hp hblk
  have retained : ∀ b, owned b → m'.blocks b = none ∨ owned' b := by
    intro b hb
    apply owned_after_update_stream (sw' := .inflate iw') hnd_sw_fst hsw0_mem _ ((hown b).mp hb)
    apply inflate_owned_retained hst_eq
    intro w hw
    rcases hwin_rel with h | ⟨hn, _⟩
    · exact Or.inr (h.trans hw)
    · simp [hn] at hw
  exact ⟨owned', hown'_sub_alloc, hown'_alloc, ⟨hownf, retained⟩,
    LocalEffect_to_ZlibInv hInv heff hm0_ok streamWits' gzWits hms' hmg hnd_v hnd_all'
      (fun _ => Iff.rfl) hsw_inv' (fun gw hgw => hunt_gz gw hgw trivial)
      (fun gw hgw => hInv.gzSafe_of_blocks hmg hgw (hunt_gzb gw hgw trivial _ (by simp [GzWitness.ownedList])) (congrArg OSState.strerrorBlk heff.2.1))
      (fun gw hgw => hInv.gzRest_of_blocks hmg hgw (hunt_gzb gw hgw trivial _ (by simp [GzWitness.ownedList]))) (noNewStreams (fun _ h => h))
      (by
        by_cases hWe : W os.errnoBlk
        · exact Or.inr (hWerr hWe)
        · have hno : ∀ b, (TouchesBlock mr b ∨ mb b) → b ≠ os.errnoBlk := by
            intro b hb he; subst he
            rcases htouch _ hb with h | h | h
            · exact hInv.stream_ne_errno hhas h.symm
            · exact hInv.owned_ne_errno (hsw0_own _ (by simpa [StreamWit.ownedList] using h)) rfl
            · exact hWe h
          exact Or.inl ⟨fun ht => hno _ (Or.inl ht) rfl, fun hm => hno _ (Or.inr hm) rfl⟩)⟩

end Zlib.Proof.InflateMain

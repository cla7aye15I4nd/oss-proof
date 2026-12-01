import Zlib.Proof.Inflate.Init
import Zlib.Proof.Gzlib.Core

/-!
# Safety & Bounded-Termination Proofs for Inflate Auxiliaries & Helpers
(`Zlib.Proof.InflateAux`)

Provides Method-2 (`SymHeap` + `SymHeapBridge` + `LocalEffect`) proofs for:
1. Reusable `ZlibInv` update helpers (`update_inflate_stream_alloc`, `add_inflate_stream`,
   `remove_inflate_stream`, `mut_user_blocks`)
2. `updatewindow_frozenSpec` (`UpdatewindowPre` / `FrozenUpdatewindowPost`)
3. `syncsearch_frozenSpec` (`SyncsearchPre` / `FrozenSyncsearchPost`)
4. `inflateGetDictionary_safe` (`inflateGetDictionary_contract`)
5. `inflateSetDictionary_safe` (`inflateSetDictionary_contract`)
6. `inflateSync_safe` (`inflateSync_contract`)
7. `inflateCopy_safe` (`inflateCopy_contract`)
-/

namespace Zlib.Proof.InflateAux

open C99 Machine C99.Sem C99.Proof VCGen Zlib.Spec Zlib.Inflate Zlib.Proof
  Zlib.Proof.InflateReset Zlib.Proof.InflateInit

set_option maxRecDepth 200000

private abbrev BV32 := BitVec IntKind.i32.bits
private abbrev BVU32 := BitVec IntKind.u32.bits
private abbrev BV64 := BitVec IntKind.u64.bits

local macro "vc_steps" : tactic => `(tactic| (
  vc_unfold_to_loop
  try simp only [forall_eq, eq_self, true_and, and_true]
  vc_unfold_to_loop
  try simp only [forall_eq, eq_self, true_and, and_true]
  vc_unfold_to_loop
  try simp only [forall_eq, eq_self, true_and, and_true]
  vc_unfold_to_loop
  try simp only [forall_eq, eq_self, true_and, and_true]))

/-! ## 1. Reusable `ZlibInv` Update Helpers -/

private theorem nodup_append_disj_aux {α : Type _} {l₁ l₂ : List α}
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

private theorem nodup_append_of_disj_aux {α : Type _} {l₁ l₂ : List α}
    (h1 : l₁.Nodup) (h2 : l₂.Nodup) (hd : ∀ x, x ∈ l₁ → x ∉ l₂) :
    (l₁ ++ l₂).Nodup := by
  induction l₁ with
  | nil => simpa using h2
  | cons a t ih =>
    rw [List.nodup_cons] at h1
    simp only [List.cons_append, List.nodup_cons, List.mem_append, not_or]
    exact ⟨⟨h1.1, hd a (.head _)⟩, ih h1.2 (fun x hx => hd x (.tail _ hx))⟩

private theorem eq_of_nodup_map_fst_aux {α β : Type _} {l : List (α × β)}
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

private theorem stream_ne_errno_aux {prog : Prog} {gEnv : Env} {m0 m : Mem} {os0 os : OSState}
    {v : ClientView} {owned : BlockSet} {p : BlockId × StreamWit}
    (hInv : ZlibInv prog gEnv m0 os0 v owned m os)
    (hp_inv : StreamStateInv prog.tags gEnv m p.1 p.2.kind p.2) : p.1 ≠ os.errnoBlk := by
  rcases p with ⟨pb, pw⟩
  dsimp only at hp_inv ⊢
  intro heq; subst heq
  have hst_f := hp_inv.state_eq
  obtain ⟨eblk, heb, hesz, _, _, _⟩ := hInv.toBaseInv.errnoValid
  unfold readField? at hst_f
  rw [hInv.2.1.prog_tags_eq, fieldLayout_z_stream_s_state, ← hInv.2.1.prog_tags_eq] at hst_f
  unfold Sem.readVal Mem.readBytes at hst_f
  have hbad : Mem.inBounds eblk 56 8 = false := by simp [Mem.inBounds, hesz]
  cases ha : Mem.isAligned eblk 56 8 <;>
    simp [ha, CTy.unqual, heb, hbad, guard, failure, Alternative.failure, bind, Option.bind] at hst_f

private theorem stream_owned_disj_aux {streamWits : List (BlockId × StreamWit)} {sb : BlockId} {iw : InflateWitness}
    (hnd_sflat : (streamWits.flatMap (fun p => p.2.ownedList)).Nodup)
    (hsw0_mem : (sb, .inflate iw) ∈ streamWits) :
    ∀ p ∈ streamWits, p.1 ≠ sb → ∀ y ∈ p.2.ownedList, y ∉ iw.ownedList := by
  intro p hp hne
  have hp_ne : p ≠ (sb, .inflate iw) := fun heq => hne (congrArg Prod.fst heq)
  induction streamWits with
  | nil => cases hp
  | cons hd tl ih =>
    rw [List.flatMap_cons] at hnd_sflat
    obtain ⟨_, hnd_tl, hd_disj⟩ := nodup_append_disj_aux hnd_sflat
    rcases List.mem_cons.mp hp with rfl | hpt <;> rcases List.mem_cons.mp hsw0_mem with h0hd | h0tl
    · exact False.elim (hp_ne h0hd.symm)
    · intro y hy hy_iw; exact hd_disj y hy (List.mem_flatMap.mpr ⟨(sb, .inflate iw), h0tl, hy_iw⟩)
    · subst h0hd; intro y hy hy_iw; exact hd_disj y hy_iw (List.mem_flatMap.mpr ⟨p, hpt, hy⟩)
    · exact ih hnd_tl h0tl hpt

private theorem mem_flatMap_filter_ne {α β : Type _} [DecidableEq α]
    {f : α → List β} {l : List α} {p : α → Bool} {x : β}
    (h : x ∈ (l.filter p).flatMap f) : x ∈ l.flatMap f := by
  rw [List.mem_flatMap] at h ⊢
  rcases h with ⟨a, ha, hx⟩
  exact ⟨a, (List.mem_filter.mp ha).1, hx⟩

private theorem nodup_flatMap_filter {α β : Type _}
    {f : α → List β} {l : List α} (p : α → Bool)
    (h : (l.flatMap f).Nodup) : ((l.filter p).flatMap f).Nodup := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.flatMap_cons] at h
    obtain ⟨ha, ht, hdisj⟩ := nodup_append_disj_aux h
    simp only [List.filter_cons]
    cases hp : p a
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact ih ht
    · simp only [↓reduceIte, List.flatMap_cons]
      refine nodup_append_of_disj_aux ha (ih ht) (fun x hxa hxt => ?_)
      rw [List.mem_flatMap] at hxt
      rcases hxt with ⟨b, hb, hxb⟩
      exact hdisj x hxa (List.mem_flatMap.mpr ⟨b, (List.mem_filter.mp hb).1, hxb⟩)

private theorem nodup_flatMap_update_fresh {α β : Type _}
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
    obtain ⟨hnd_a, hnd_t, hdisj⟩ := nodup_append_disj_aux hnd
    obtain ⟨hnd_ga, hsub_ga⟩ := hupd a (.head _)
    obtain ⟨hnd_gt, hsub_gt⟩ := ih hnd_t
      (fun x hfx hxt => hfresh x hfx (List.mem_append_right _ hxt))
      (fun b hb => hupd b (.tail _ hb))
      (fun b1 b2 hb1 hb2 x hx1 hx2 hfx => huniq_fresh b1 b2 (.tail _ hb1) (.tail _ hb2) x hx1 hx2 hfx)
      hl_nd.2
    simp only [List.map_cons, List.flatMap_cons]
    refine ⟨nodup_append_of_disj_aux hnd_ga hnd_gt (fun x hxa hxt => ?_), fun x hx => ?_⟩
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

private theorem nodup_of_map_aux {α β : Type _} (f : α → β) {l : List α}
    (h : (l.map f).Nodup) : l.Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons a t ih =>
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at h
    exact List.nodup_cons.mpr ⟨fun hat => h.1 ⟨a, hat, rfl⟩, ih h.2⟩

/-- `ZlibInv` update for an existing `inflate` stream that mutates `iw.ownedList` and optionally
allocates a brand-new window block `wb` (`iw.win? = none ∧ iw'.win? = some wb`). -/
theorem ZlibInv.update_inflate_stream_alloc
    {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {v : ClientView} {owned : BlockSet} {m m' : Mem} {os : OSState}
    {sb : BlockId} {iw iw' : InflateWitness} {alloced : BlockId → Prop}
    (hInv : ZlibInv prog gEnv m0 os0 v owned m os)
    (hhas : (sb, .inflate) ∈ v.streams)
    (hsb_not_own : ¬ owned sb)
    (hiw_inv : InflateStateInv prog.tags gEnv m (.ptr sb 0) iw)
    (hiw'_inv : InflateStateInv prog.tags gEnv m' (.ptr sb 0) iw')
    (hst_eq : iw'.stBid = iw.stBid)
    (hwin_rel : iw'.win? = iw.win? ∨
      (iw.win? = none ∧ ∃ wb, iw'.win? = some wb ∧
        (m.blocks wb).isNone = true ∧ wb ≠ sb ∧ (m0.blocks wb).isNone = true ∧ wb ≠ os0.errnoBlk))
    (halloc_ok : ∀ b, alloced b →
      iw.win? = none ∧ iw'.win? = some b ∧ (m.blocks b).isNone = true ∧
      (m0.blocks b).isNone = true ∧ b ≠ os0.errnoBlk)
    (heff : LocalEffect m m' os os [] (fun b => b ∈ iw.ownedList) alloced (fun _ => False)) :
    ∃ owned',
      (∀ b, owned' b → owned b ∨ alloced b) ∧
      (∀ b, alloced b → owned' b) ∧
      OwnedFresh m owned owned' ∧
      ZlibInv prog gEnv m0 os0 v owned' m' os := by
  obtain ⟨streamWits, gzWits, sw0, hms, hmg, hnd_v, hnd_all, hown, hst, hgz,
    hsw0_mem, hsw0_kind, hsw0_inv, _, hsw0_own, hsw0_fresh⟩ := hInv.lookup_stream hhas
  have hnd_sw_fst : (streamWits.map Prod.fst).Nodup := by
    have heq : streamWits.map Prod.fst = v.streams.map Prod.fst := by rw [← hms, List.map_map]; rfl
    rw [heq]; exact hnd_v
  have hnd_sw : streamWits.Nodup := nodup_of_map_aux Prod.fst hnd_sw_fst
  obtain ⟨hnd_sflat, hnd_gflat, hdisj_sg⟩ := nodup_append_disj_aux hnd_all
  have hsw0_eq : sw0 = .inflate iw := by
    cases sw0 with
    | deflate _ | inflateBack _ => cases hsw0_kind
    | inflate iw0 =>
      dsimp only [StreamStateInv] at hsw0_inv
      have := hsw0_inv.toPreReset.unique hiw_inv.toPreReset
      subst this; rfl
  subst hsw0_eq
  let upd : BlockId × StreamWit → BlockId × StreamWit :=
    fun p => if p.1 = sb then (sb, .inflate iw') else p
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
    by_cases hpsb : p.1 = sb
    · have hpeq := eq_of_nodup_map_fst_aux hnd_sw_fst hp hsw0_mem hpsb
      subst hpeq; simp only [upd, ↓reduceIte, StreamWit.ownedList]
      exact ⟨hiw'_nd, hsub_iw'⟩
    · simp only [upd, hpsb, ↓reduceIte]
      have hnd_p : p.2.ownedList.Nodup := by
        clear hsw0_mem hms hst hnd_all hnd_sw_fst hdisj_sg hown hnd_sw
        induction streamWits with
        | nil => cases hp
        | cons a t ih =>
          rw [List.flatMap_cons] at hnd_sflat
          obtain ⟨ha, ht, _⟩ := nodup_append_disj_aux hnd_sflat
          rcases List.mem_cons.mp hp with rfl | hpt
          · exact ha
          · exact ih ht hpt
      exact ⟨hnd_p, fun _ hx => Or.inl hx⟩
  obtain ⟨hnd_sflat', hsub_sflat'⟩ := nodup_flatMap_update_fresh
    (fun p => p.2.ownedList) upd freshPred streamWits hnd_sflat
    (fun x hfx hmem => hfresh_not_own x hfx ((hown x).mpr (List.mem_append_left _ hmem)))
    hupd_props
    (fun a1 a2 ha1 ha2 x hx1 hx2 hfx => by
      have h1 : a1.1 = sb := by
        by_cases hne : a1.1 = sb
        · exact hne
        · simp only [upd, hne, ↓reduceIte] at hx1
          exact False.elim (hfresh_not_own x hfx ((hown x).mpr (List.mem_append_left _ (List.mem_flatMap.mpr ⟨a1, ha1, hx1⟩))))
      have h2 : a2.1 = sb := by
        by_cases hne : a2.1 = sb
        · exact hne
        · simp only [upd, hne, ↓reduceIte] at hx2
          exact False.elim (hfresh_not_own x hfx ((hown x).mpr (List.mem_append_left _ (List.mem_flatMap.mpr ⟨a2, ha2, hx2⟩))))
      exact eq_of_nodup_map_fst_aux hnd_sw_fst ha1 ha2 (h1.trans h2.symm))
    hnd_sw
  have hnd_all' : (allOwnedList streamWits' gzWits).Nodup :=
    nodup_append_of_disj_aux hnd_sflat' hnd_gflat fun x hx1 hx2 => by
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
    refine ⟨(sb, .inflate iw'), List.mem_map.mpr ⟨(sb, .inflate iw), hsw0_mem, by simp [upd]⟩, ?_⟩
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
    have hmap_eq : ∀ (l : List (BlockId × StreamWit)),
        (∀ p ∈ l, p.1 = sb → p = (sb, .inflate iw)) →
        (l.map upd).map (fun p => (p.1, p.2.kind)) = l.map (fun p => (p.1, p.2.kind)) := by
      intro l huniq
      induction l with
      | nil => rfl
      | cons p tl ih =>
        simp only [List.map_cons]
        rw [ih (fun q hq => huniq q (.tail _ hq))]
        by_cases hp : p.1 = sb
        · rw [huniq p (.head _) hp]; simp [upd, StreamWit.kind]
        · simp [upd, hp]
    exact hmap_eq streamWits (fun p hp hpsb => eq_of_nodup_map_fst_aux hnd_sw_fst hp hsw0_mem hpsb)
  have hnot_own'_of_some : ∀ b, (m.blocks b).isSome = true → ¬ owned b → ¬ owned' b := by
    intro b hsome hno ho'
    rcases hown'_sub_fresh b ho' with ho | ⟨_, _, hnone⟩
    · exact hno ho
    · rw [Option.isNone_iff_eq_none] at hnone; rw [hnone] at hsome; cases hsome
  have hm0_ok : ∀ b, (m0.blocks b).isSome = true → b ≠ os0.errnoBlk →
      ¬ TouchesBlock [] b ∧ b ∉ iw.ownedList ∧ ¬ False := by
    intro b hm0b _
    refine ⟨touchesBlock_nil b, fun hmem => ?_, id⟩
    have hf := (hsw0_fresh b hmem).1
    cases h0 : m0.blocks b <;> simp [h0] at hm0b hf
  have hroG : ∀ b blk, m.blocks b = some blk → blk.kind = .global → blk.perm = .ro →
      m'.blocks b = m.blocks b := by
    intro b blk hbm hgl _
    have hnot_iw : b ∉ iw.ownedList := fun hm => by
      obtain ⟨_, hhb, hhk, _⟩ := hiw_inv.owned_heap b hm
      rw [hbm] at hhb; cases hhb; rw [hgl] at hhk; cases hhk
    exact heff.2.2.1 b (by simp [hbm]) (touchesBlock_nil b) hnot_iw id
  have hdisj_other := stream_owned_disj_aux hnd_sflat hsw0_mem
  have hsw_old : ∀ p ∈ streamWits, StreamStateInv prog.tags gEnv m p.1 p.2.kind p.2 ∧ p.1 ∉ p.2.ownedList :=
    fun p hp => ⟨(hst p hp).1, fun hm => (hst p hp).2.1 ((hown p.1).mpr (mem_allOwnedList_of_stream hp hm))⟩
  have ⟨⟨hunt_sw, hunt_gz⟩, hunt_gzb⟩ := LocalEffect_to_ZlibInv_untouched_others'
    (owned' := owned') (LocalEffect.to_osLocalEffect heff) hsw_old hgz hroG
    (fun p => p.1 ≠ sb) (fun _ => True)
    (fun p hp hne_p => by
      obtain ⟨hp_inv, hp_not_own, hp_not_win⟩ := hst p hp
      have hp_some : (m.blocks p.1).isSome = true := by
        have hst_f := hp_inv.state_eq
        have hp_ne_st : p.1 ≠ p.2.stBid := fun heq => hp_not_own (heq ▸ (hown p.2.stBid).mpr (mem_allOwnedList_of_stream hp p.2.stBid_mem_ownedList))
        cases hpb : m.blocks p.1 with
        | some _ => rfl
        | none =>
          exfalso; unfold readField? Sem.readVal Mem.readBytes at hst_f
          cases hfl : fieldLayout? prog.tags (.structTy "z_stream_s") "state" with
          | none => simp [hfl] at hst_f
          | some fl =>
            simp only [hfl, bind, Option.bind] at hst_f
            cases hu : fl.2.unqual <;> simp [hu, hpb, CTy.intKind?, CTy.unqual] at hst_f
            exact hp_ne_st hst_f.1
      have hp_ne_err : p.1 ≠ os.errnoBlk := stream_ne_errno_aux hInv hp_inv
      refine ⟨⟨touchesBlock_nil _, fun hm => hp_not_own (hsw0_own _ hm), id, hp_ne_err, fun _ => rfl⟩,
        fun y hy => ⟨touchesBlock_nil _, hdisj_other p hp hne_p y hy, id,
          fun heq => by
            have hy_own := (hown y).mpr (mem_allOwnedList_of_stream hp hy)
            have hfr := hInv.owned_heap_not_m0 hy_own
            exact hfr.2.2 (heq.trans hInv.toBaseInv.errnoBlkEq),
          fun _ => rfl⟩,
        fun ibw heq => ⟨id, fun _ => rfl, ?_⟩,
        hnot_own'_of_some p.1 hp_some hp_not_own⟩
      · rcases p with ⟨pb, dw | iw_p | ibw'⟩
        · cases heq
        · cases heq
        · dsimp only at heq hp_inv; injection heq with heq_ibw; subst ibw'
          dsimp only [StreamStateInv, StreamWit.kind] at hp_inv
          rcases hp_inv.2.2.2.2.2.1 with ⟨_, _, wblk, hpeq_w, hwb, _⟩
          cases hpeq_w
          exact hnot_own'_of_some ibw.winBid (by simp [hwb]) (hp_not_win ibw rfl))
    (fun gw hgw _ y hy => ⟨touchesBlock_nil _,
      fun hy_iw => hdisj_sg y (List.mem_flatMap.mpr ⟨(sb, .inflate iw), hsw0_mem, hy_iw⟩)
        (List.mem_flatMap.mpr ⟨gw, hgw, hy⟩),
      id,
      fun heq => (hInv.owned_heap_not_m0 ((hown y).mpr (mem_allOwnedList_of_gz hgw hy))).2.2
        (heq.trans hInv.toBaseInv.errnoBlkEq),
      fun _ => rfl⟩)
  have hsw_inv' : ∀ p' ∈ streamWits',
      StreamStateInv prog.tags gEnv m' p'.1 p'.2.kind p'.2 ∧ ¬ owned' p'.1 ∧
      (∀ ibw, p'.2 = .inflateBack ibw → ¬ owned' ibw.winBid) := by
    intro p' hp'
    rcases List.mem_map.mp hp' with ⟨p, hp, rfl⟩
    by_cases hpsb : p.1 = sb
    · simp only [upd, hpsb, ↓reduceIte, StreamStateInv, StreamWit.kind]
      refine ⟨hiw'_inv, ?_, fun _ h => by cases h⟩
      intro ho'
      rcases hown'_sub_fresh sb ho' with ho | ⟨_, hws, _⟩
      · exact hsb_not_own ho
      · rcases hwin_rel with hweq | ⟨_, wb, hws', _, hne_wb, _⟩
        · rw [hweq] at hws; exact hsb_not_own (hsw0_own sb (by simp [StreamWit.ownedList, InflateWitness.ownedList, hws]))
        · rw [hws'] at hws; injection hws with heq; exact hne_wb heq
    · simp only [upd, hpsb, ↓reduceIte]
      exact hunt_sw p hp hpsb
  exact ⟨owned', hown'_sub_alloc, hown'_alloc, hownf,
    LocalEffect_to_ZlibInv hInv heff hm0_ok streamWits' gzWits hms' hmg hnd_v hnd_all'
      (fun _ => Iff.rfl) hsw_inv' (fun gw hgw => hunt_gz gw hgw trivial)
      (fun gw hgw => hInv.gzSafe_of_blocks hmg hgw (hunt_gzb gw hgw trivial _ (by simp [GzWitness.ownedList])) (congrArg OSState.strerrorBlk heff.2.1))
      (fun gw hgw => hInv.gzRest_of_blocks hmg hgw (hunt_gzb gw hgw trivial _ (by simp [GzWitness.ownedList]))) (noNewStreams (fun _ h => h))
      (Or.inl ⟨touchesBlock_nil _, (fun h => hInv.owned_ne_errno (hsw0_own _ (by simpa [StreamWit.ownedList] using h)) rfl)⟩)⟩

/-- `ZlibInv` update for adding a brand-new `inflate` stream `(sb, .inflate iw)` whose owned blocks
were all freshly allocated (`alloced = fun b => b ∈ iw.ownedList`). Covers `inflateInit2_`,
`inflateInit_`, and `inflateCopy`. -/
theorem ZlibInv.add_inflate_stream
    {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {v : ClientView} {owned : BlockSet} {m m' : Mem} {os : OSState}
    {sb : BlockId} {iw : InflateWitness}
    (hInv : ZlibInv prog gEnv m0 os0 v owned m os)
    (hno_stream : ∀ k, ¬ v.hasStream (.ptr sb 0) k)
    (hsb_tc : TypedCell prog.tags m (.ptr sb 0) (.structTy "z_stream_s"))
    (hsb_not_own : ¬ owned sb)
    (hiw_inv : InflateStateInv prog.tags gEnv m' (.ptr sb 0) iw)
    (hiw_fresh : ∀ b ∈ iw.ownedList, (m.blocks b).isNone = true ∧ (m0.blocks b).isNone = true ∧
      b ≠ os0.errnoBlk ∧ b ≠ sb)
    (heff : LocalEffect m m' os os [(sb, 0, 112)] (fun _ => False) (fun b => b ∈ iw.ownedList) (fun _ => False)) :
    ∃ owned',
      (∀ b, owned' b ↔ owned b ∨ b ∈ iw.ownedList) ∧
      OwnedFresh m owned owned' ∧
      ZlibInv prog gEnv m0 os0 (v.addStream (.ptr sb 0) .inflate) owned' m' os := by
  rcases hInv with ⟨hBase, hAll, hNonErr, hErrmsg, streamWits, gzWits, hms, hmg, hnd_v, hnd_all, hown, hst, hgz, hstr⟩
  have hInv : ZlibInv prog gEnv m0 os0 v owned m os :=
    ⟨hBase, hAll, hNonErr, hErrmsg, streamWits, gzWits, hms, hmg, hnd_v, hnd_all, hown, hst, hgz, hstr⟩
  let streamWits' := (sb, .inflate iw) :: streamWits
  let v' := v.addStream (.ptr sb 0) .inflate
  let owned' : BlockSet := fun b => b ∈ allOwnedList streamWits' gzWits
  have hms' : streamWits'.map (fun p => (p.1, p.2.kind)) = v'.streams := by
    simp only [streamWits', v', ClientView.addStream, PtrBlock, List.map_cons, hms]; rfl
  have hsb_not_in_v : sb ∉ v.streams.map Prod.fst := by
    intro hm
    rcases List.mem_map.mp hm with ⟨⟨b, k⟩, hmem, rfl⟩
    exact hno_stream k ⟨b, rfl, hmem⟩
  have hnd_v' : (v'.streams.map Prod.fst).Nodup := by
    simp only [v', ClientView.addStream, PtrBlock, List.map_cons, List.nodup_cons]
    exact ⟨hsb_not_in_v, hnd_v⟩
  have hiw_nd : iw.ownedList.Nodup := by
    cases hwin : iw.win? with
    | none => simp [InflateWitness.ownedList, hwin]
    | some wb => simp [InflateWitness.ownedList, hwin, Ne.symm (hiw_inv.2.1 wb hwin)]
  have hiw_not_old : ∀ b ∈ iw.ownedList, b ∉ allOwnedList streamWits gzWits := by
    intro b hb hmem
    have hnone := (hiw_fresh b hb).1
    have hex : ∃ blk, m.blocks b = some blk ∧ blk.kind = .heap ∧ blk.perm = .rw := by
      simp only [allOwnedList, List.mem_append, List.mem_flatMap] at hmem
      rcases hmem with ⟨p, hp, hbp⟩ | ⟨gw, hgw, hbg⟩
      · exact (hst p hp).1.owned_heap b hbp
      · exact (hgz gw hgw).owned_heap b hbg
    obtain ⟨blk, hbm, _, _⟩ := hex
    rw [Option.isNone_iff_eq_none] at hnone
    rw [hbm] at hnone; cases hnone
  have hnd_all' : (allOwnedList streamWits' gzWits).Nodup := by
    simp only [allOwnedList, streamWits', List.flatMap_cons, List.append_assoc]
    exact nodup_append_of_disj_aux hiw_nd hnd_all hiw_not_old
  have hown'_iff : ∀ b, owned' b ↔ owned b ∨ b ∈ iw.ownedList := by
    intro b
    rw [hown b]
    dsimp only [owned', streamWits', allOwnedList]
    rw [List.flatMap_cons, List.append_assoc, List.mem_append]
    change b ∈ iw.ownedList ∨ b ∈ allOwnedList streamWits gzWits ↔
      b ∈ allOwnedList streamWits gzWits ∨ b ∈ iw.ownedList
    exact ⟨fun h => h.elim Or.inr Or.inl, fun h => h.elim Or.inr Or.inl⟩
  have hownf : OwnedFresh m owned owned' := fun b hb =>
    ((hown'_iff b).mp hb).imp id fun hmem => (hiw_fresh b hmem).1
  have hsb_ne_err := hInv.ne_errno_of_zstream hsb_tc
  rcases hsb_tc with ⟨_, _, sblk0, hpeq0, hsblk0, hsperm0, _, _⟩
  cases hpeq0
  have hm0_ok : ∀ b, (m0.blocks b).isSome = true → b ≠ os0.errnoBlk →
      ¬ TouchesBlock [(sb, 0, 112)] b ∧ ¬ False ∧ ¬ False := by
    intro b hm0b hne
    have hne_sb : b ≠ sb := hInv.m0_blocks_disjoint_of_writable hsblk0 hsperm0 b hm0b hne
    exact ⟨by rintro ⟨r, hr, hrb⟩; simp at hr; subst hr; exact hne_sb hrb.symm, id, id⟩
  have hroG : ∀ b blk, m.blocks b = some blk → blk.kind = .global → blk.perm = .ro →
      m'.blocks b = m.blocks b := by
    intro b blk hbm _ hro
    have hne_sb : b ≠ sb := fun heq => by subst heq; rw [hsblk0] at hbm; cases hbm; rw [hsperm0] at hro; cases hro
    exact heff.2.2.1 b (by simp [hbm])
      (by rintro ⟨r, hr, hrb⟩; simp at hr; subst hr; exact hne_sb hrb.symm) id id
  have hnot_iw_of_some : ∀ b, (m.blocks b).isSome = true → b ∉ iw.ownedList := by
    intro b hsome hm
    have hnone := (hiw_fresh b hm).1
    rw [Option.isNone_iff_eq_none] at hnone; rw [hnone] at hsome; cases hsome
  have hsw_old : ∀ p ∈ streamWits, StreamStateInv prog.tags gEnv m p.1 p.2.kind p.2 ∧ p.1 ∉ p.2.ownedList :=
    fun p hp => ⟨(hst p hp).1, fun hm => (hst p hp).2.1 ((hown p.1).mpr (mem_allOwnedList_of_stream hp hm))⟩
  have ⟨⟨hunt_sw, hunt_gz⟩, hunt_gzb⟩ := LocalEffect_to_ZlibInv_untouched_others'
    (owned' := owned') (LocalEffect.to_osLocalEffect heff) hsw_old hgz hroG
    (fun _ => True) (fun _ => True)
    (fun p hp _ => by
      obtain ⟨hp_inv, hp_not_own, hp_not_win⟩ := hst p hp
      have hp_ne_sb : p.1 ≠ sb := fun heq =>
        hsb_not_in_v (heq ▸ hms ▸ List.mem_map.mpr ⟨(p.1, p.2.kind), List.mem_map.mpr ⟨p, hp, rfl⟩, rfl⟩)
      have hp_some : (m.blocks p.1).isSome = true := by
        have hst_f := hp_inv.state_eq
        have hp_ne_st : p.1 ≠ p.2.stBid := fun heq => hp_not_own (heq ▸ (hown p.2.stBid).mpr (mem_allOwnedList_of_stream hp p.2.stBid_mem_ownedList))
        cases hpb : m.blocks p.1 with
        | some _ => rfl
        | none =>
          exfalso; unfold readField? Sem.readVal Mem.readBytes at hst_f
          cases hfl : fieldLayout? prog.tags (.structTy "z_stream_s") "state" with
          | none => simp [hfl] at hst_f
          | some fl =>
            simp only [hfl, bind, Option.bind] at hst_f
            cases hu : fl.2.unqual <;> simp [hu, hpb, CTy.intKind?, CTy.unqual] at hst_f
            exact hp_ne_st hst_f.1
      have hp_ne_err : p.1 ≠ os.errnoBlk := stream_ne_errno_aux hInv hp_inv
      refine ⟨⟨by rintro ⟨r, hr, hrb⟩; simp at hr; subst hr; exact hp_ne_sb hrb.symm, id, id, hp_ne_err, fun _ => rfl⟩,
        fun y hy => ⟨by
            rintro ⟨r, hr, hrb⟩; simp at hr; subst hr; dsimp only at hrb; subst hrb
            exact hsb_not_own ((hown sb).mpr (mem_allOwnedList_of_stream hp hy)),
          id, id,
          fun heq => (hInv.owned_heap_not_m0 ((hown y).mpr (mem_allOwnedList_of_stream hp hy))).2.2
            (heq.trans hBase.errnoBlkEq),
          fun _ => rfl⟩,
        fun ibw heq => ⟨id, fun _ => rfl, fun ho' => by
          rcases (hown'_iff ibw.winBid).mp ho' with ho | hmem
          · exact hp_not_win ibw heq ho
          · rcases p with ⟨pb, dw | iw_p | ibw'⟩
            · cases heq
            · cases heq
            · dsimp only at heq hp_inv; injection heq with heq_ibw; subst ibw'
              dsimp only [StreamStateInv, StreamWit.kind] at hp_inv
              rcases hp_inv.2.2.2.2.2.1 with ⟨_, _, wblk, hpeq_w, hwb, _⟩
              cases hpeq_w
              exact hnot_iw_of_some ibw.winBid (by simp [hwb]) hmem⟩,
        fun ho' => ((hown'_iff p.1).mp ho').elim hp_not_own (hnot_iw_of_some p.1 hp_some)⟩)
    (fun gw hgw _ y hy => ⟨by
        rintro ⟨r, hr, hrb⟩; simp at hr; subst hr; dsimp only at hrb; subst hrb
        exact hsb_not_own ((hown sb).mpr (mem_allOwnedList_of_gz hgw hy)),
      id, id,
      fun heq => (hInv.owned_heap_not_m0 ((hown y).mpr (mem_allOwnedList_of_gz hgw hy))).2.2
        (heq.trans hBase.errnoBlkEq),
      fun _ => rfl⟩)
  have hsw_inv' : ∀ p' ∈ streamWits',
      StreamStateInv prog.tags gEnv m' p'.1 p'.2.kind p'.2 ∧ ¬ owned' p'.1 ∧
      (∀ ibw, p'.2 = .inflateBack ibw → ¬ owned' ibw.winBid) := by
    intro p' hp'
    rcases List.mem_cons.mp hp' with rfl | hpt
    · refine ⟨hiw_inv, fun ho' => ((hown'_iff sb).mp ho').elim hsb_not_own
        (fun hm => (hiw_fresh sb hm).2.2.2 rfl), fun _ h => by cases h⟩
    · exact hunt_sw p' hpt trivial
  exact ⟨owned', hown'_iff, hownf,
    LocalEffect_to_ZlibInv hInv heff hm0_ok streamWits' gzWits hms' hmg hnd_v' hnd_all'
      (fun _ => Iff.rfl) hsw_inv' (fun gw hgw => hunt_gz gw hgw trivial)
      (fun gw hgw => hInv.gzSafe_of_blocks hmg hgw (hunt_gzb gw hgw trivial _ (by simp [GzWitness.ownedList])) (congrArg OSState.strerrorBlk heff.2.1))
      (fun gw hgw => hInv.gzRest_of_blocks hmg hgw (hunt_gzb gw hgw trivial _ (by simp [GzWitness.ownedList]))) (fun b k hbk hold => by
        have hbk' : (b, k) ∈ (v.addStream (.ptr sb 0) .inflate).streams := hbk
        simp only [ClientView.addStream, PtrBlock, List.mem_cons] at hbk'
        rcases hbk' with h | h
        · cases h; exact ⟨sblk0, hsblk0, hsperm0⟩
        · exact absurd h hold)
      (Or.inl (errno_fp_single (mb := fun _ => False) hsb_ne_err id))⟩

/-- `ZlibInv` update for removing a closed `inflate` stream `(sb, .inflate iw)` whose owned blocks
were all freed (`freed = fun b => b ∈ iw.ownedList`). Covers `inflateEnd`. -/
theorem ZlibInv.remove_inflate_stream
    {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {v : ClientView} {owned : BlockSet} {m m' : Mem} {os : OSState}
    {sb : BlockId} {iw : InflateWitness}
    (hInv : ZlibInv prog gEnv m0 os0 v owned m os)
    (hhas : (sb, .inflate) ∈ v.streams)
    (hsb_tc : TypedCell prog.tags m (.ptr sb 0) (.structTy "z_stream_s"))
    (hsb_not_own : ¬ owned sb)
    (hiw_inv : InflateStateInv prog.tags gEnv m (.ptr sb 0) iw)
    (heff : LocalEffect m m' os os [(sb, 0, 112)] (fun _ => False) (fun _ => False) (fun b => b ∈ iw.ownedList)) :
    ∃ owned',
      (∀ b, owned' b → owned b) ∧
      OwnedFresh m owned owned' ∧
      ZlibInv prog gEnv m0 os0 (v.removeStream (.ptr sb 0)) owned' m' os := by
  obtain ⟨streamWits, gzWits, sw0, hms, hmg, hnd_v, hnd_all, hown, hst, hgz,
    hsw0_mem, hsw0_kind, hsw0_inv, _, hsw0_own, hsw0_fresh⟩ := hInv.lookup_stream hhas
  have hnd_sw_fst : (streamWits.map Prod.fst).Nodup := by
    have heq : streamWits.map Prod.fst = v.streams.map Prod.fst := by rw [← hms, List.map_map]; rfl
    rw [heq]; exact hnd_v
  obtain ⟨hnd_sflat, hnd_gflat, hdisj_sg⟩ := nodup_append_disj_aux hnd_all
  have hsw0_eq : sw0 = .inflate iw := by
    cases sw0 with
    | deflate _ | inflateBack _ => cases hsw0_kind
    | inflate iw0 =>
      dsimp only [StreamStateInv] at hsw0_inv
      have := hsw0_inv.toPreReset.unique hiw_inv.toPreReset
      subst this; rfl
  subst hsw0_eq
  let streamWits' := streamWits.filter (fun p => p.1 != sb)
  let v' := v.removeStream (.ptr sb 0)
  let owned' : BlockSet := fun b => b ∈ allOwnedList streamWits' gzWits
  have hms' : streamWits'.map (fun p => (p.1, p.2.kind)) = v'.streams := by
    simp only [streamWits', v', ClientView.removeStream, PtrBlock, ← hms]
    have aux : ∀ (l : List (BlockId × StreamWit)),
        (l.filter (fun p => p.1 != sb)).map (fun p => (p.1, p.2.kind)) =
        (l.map (fun p => (p.1, p.2.kind))).filter (fun x => x.1 != sb) := by
      intro l; induction l with
      | nil => rfl
      | cons p tl ih =>
        simp only [List.filter_cons, List.map_cons]
        cases (p.1 != sb) <;> simp only [Bool.false_eq_true, ↓reduceIte, List.map_cons, ih]
    exact aux streamWits
  have hnd_v' : (v'.streams.map Prod.fst).Nodup := by
    simp only [v', ClientView.removeStream, PtrBlock]
    have : (v.streams.filter (fun x => x.1 != sb)).map Prod.fst =
        (v.streams.map Prod.fst).filter (fun x => x != sb) := by
      have aux : ∀ (l : List (BlockId × StreamKind)),
          (l.filter (fun x => x.1 != sb)).map Prod.fst =
          (l.map Prod.fst).filter (fun x => x != sb) := by
        intro l; induction l with
        | nil => rfl
        | cons p tl ih =>
          simp only [List.filter_cons, List.map_cons]
          cases (p.1 != sb) <;> simp only [Bool.false_eq_true, ↓reduceIte, List.map_cons, ih]
      exact aux v.streams
    rw [this]; exact hnd_v.filter _
  have hnd_sflat' : (streamWits'.flatMap (fun p => p.2.ownedList)).Nodup :=
    nodup_flatMap_filter (fun p => p.1 != sb) hnd_sflat
  have hnd_all' : (allOwnedList streamWits' gzWits).Nodup :=
    nodup_append_of_disj_aux hnd_sflat' hnd_gflat
      (fun x hx1 hx2 => hdisj_sg x (mem_flatMap_filter_ne hx1) hx2)
  have hown'_sub : ∀ b, owned' b → owned b := by
    intro b hb
    apply (hown b).mpr
    simp only [owned', allOwnedList, List.mem_append] at hb ⊢
    exact hb.imp mem_flatMap_filter_ne id
  rcases hsb_tc with ⟨_, _, sblk0, hpeq0, hsblk0, hsperm0, _, _⟩
  cases hpeq0
  have hm0_ok : ∀ b, (m0.blocks b).isSome = true → b ≠ os0.errnoBlk →
      ¬ TouchesBlock [(sb, 0, 112)] b ∧ ¬ False ∧ b ∉ iw.ownedList := by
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
  have hdisj_other := stream_owned_disj_aux hnd_sflat hsw0_mem
  have hsw_old : ∀ p ∈ streamWits, StreamStateInv prog.tags gEnv m p.1 p.2.kind p.2 ∧ p.1 ∉ p.2.ownedList :=
    fun p hp => ⟨(hst p hp).1, fun hm => (hst p hp).2.1 ((hown p.1).mpr (mem_allOwnedList_of_stream hp hm))⟩
  have ⟨⟨hunt_sw, hunt_gz⟩, hunt_gzb⟩ := LocalEffect_to_ZlibInv_untouched_others'
    (owned' := owned') (LocalEffect.to_osLocalEffect heff) hsw_old hgz hroG
    (fun p => p.1 ≠ sb) (fun _ => True)
    (fun p hp hne_p => by
      obtain ⟨hp_inv, hp_not_own, hp_not_win⟩ := hst p hp
      have hp_ne_err : p.1 ≠ os.errnoBlk := stream_ne_errno_aux hInv hp_inv
      refine ⟨⟨by rintro ⟨r, hr, hrb⟩; simp at hr; subst hr; exact hne_p hrb.symm, id,
          fun hm => hp_not_own (hsw0_own _ hm), hp_ne_err, fun _ => rfl⟩,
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
      fun hy_iw => hdisj_sg y (List.mem_flatMap.mpr ⟨(sb, .inflate iw), hsw0_mem, hy_iw⟩)
        (List.mem_flatMap.mpr ⟨gw, hgw, hy⟩),
      fun heq => (hInv.owned_heap_not_m0 ((hown y).mpr (mem_allOwnedList_of_gz hgw hy))).2.2
        (heq.trans hInv.toBaseInv.errnoBlkEq),
      fun _ => rfl⟩)
  have hsw_inv' : ∀ p' ∈ streamWits',
      StreamStateInv prog.tags gEnv m' p'.1 p'.2.kind p'.2 ∧ ¬ owned' p'.1 ∧
      (∀ ibw, p'.2 = .inflateBack ibw → ¬ owned' ibw.winBid) := by
    intro p' hp'
    obtain ⟨hm, hne⟩ := List.mem_filter.mp hp'
    exact hunt_sw p' hm (by simpa [bne_iff_ne] using hne)
  exact ⟨owned', hown'_sub, fun _ hb => Or.inl (hown'_sub _ hb),
    LocalEffect_to_ZlibInv hInv heff hm0_ok streamWits' gzWits hms' hmg hnd_v' hnd_all'
      (fun _ => Iff.rfl) hsw_inv' (fun gw hgw => hunt_gz gw hgw trivial)
      (fun gw hgw => hInv.gzSafe_of_blocks hmg hgw (hunt_gzb gw hgw trivial _ (by simp [GzWitness.ownedList])) (congrArg OSState.strerrorBlk heff.2.1))
      (fun gw hgw => hInv.gzRest_of_blocks hmg hgw (hunt_gzb gw hgw trivial _ (by simp [GzWitness.ownedList]))) (noNewStreams (fun x hx => by
        have hx' : x ∈ (v.removeStream (.ptr sb 0)).streams := hx
        simp only [ClientView.removeStream, PtrBlock, List.mem_filter] at hx'
        exact hx'.1))
      (Or.inl (errno_fp_single (mb := fun _ => False) (hInv.stream_ne_errno hhas) id))⟩

/-- `ZlibInv` preservation for caller-buffer mutations outside the owned blocks that preserve the protected stream fields,
optionally updating one live `inflate` stream's `iw.stBid`. Covers `inflateGetDictionary` and
`inflateGetHeader`. -/
theorem ZlibInv.mut_user_ranges
    {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {v : ClientView} {owned : BlockSet} {m m' : Mem} {os : OSState}
    {mr : List (BlockId × Nat × Nat)} {mb : BlockId → Prop}
    (hInv : ZlibInv prog gEnv m0 os0 v owned m os)
    (heff : LocalEffect m m' os os mr mb (fun _ => False) (fun _ => False))
    (hmr_rw : ∀ r ∈ mr, ∃ blk, m.blocks r.1 = some blk ∧ blk.perm = .rw)
    (hmr_not_own : ∀ b, TouchesBlock mr b → ¬ owned b)
    (hmr_stream : ∀ b k, (b, k) ∈ v.streams → ¬ TouchesBlock mr b ∨
      ∀ fld ∈ ["state", "zalloc", "zfree", "opaque", "adler", "data_type"],
        readField? prog.tags m' (.ptr b 0) "z_stream_s" fld = readField? prog.tags m (.ptr b 0) "z_stream_s" fld)
    (hmb_eq : ∀ b, mb b → ∃ sb iw, (sb, .inflate) ∈ v.streams ∧
      InflateStateInv prog.tags gEnv m (.ptr sb 0) iw ∧
      InflateStateInv prog.tags gEnv m' (.ptr sb 0) iw ∧
      b = iw.stBid)
    (hmr_err : ¬ TouchesBlock mr os.errnoBlk) :
    ZlibInv prog gEnv m0 os0 v owned m' os := by
  rcases hInv with ⟨hBase, hAll, hNonErr, hErrmsg, streamWits, gzWits, hms, hmg, hnd_v, hnd_all, hown, hst, hgz, hstr⟩
  have hInv : ZlibInv prog gEnv m0 os0 v owned m os :=
    ⟨hBase, hAll, hNonErr, hErrmsg, streamWits, gzWits, hms, hmg, hnd_v, hnd_all, hown, hst, hgz, hstr⟩
  have hnd_sw_fst : (streamWits.map Prod.fst).Nodup := by
    have heq : streamWits.map Prod.fst = v.streams.map Prod.fst := by rw [← hms, List.map_map]; rfl
    rw [heq]; exact hnd_v
  obtain ⟨hnd_sflat, _, hdisj_sg⟩ := nodup_append_disj_aux hnd_all
  have hm0_ok : ∀ b, (m0.blocks b).isSome = true → b ≠ os0.errnoBlk →
      ¬ TouchesBlock mr b ∧ ¬ mb b ∧ ¬ False := by
    intro b hm0b hne
    refine ⟨?_, ?_, id⟩
    · rintro ⟨r, hr, hrb⟩
      obtain ⟨blk, hbm, hperm⟩ := hmr_rw r hr
      exact hInv.m0_blocks_disjoint_of_writable hbm hperm b hm0b hne hrb.symm
    · intro hmb
      obtain ⟨sb, iw, hhas, hiw, _, rfl⟩ := hmb_eq b hmb
      obtain ⟨_, _, sw, _, _, _, _, _, _, _, _, hk, hsw_inv, _, hsw_own, hsw_fr⟩ := hInv.lookup_stream hhas
      cases sw with
      | deflate _ | inflateBack _ => cases hk
      | inflate iw0 =>
        have heq := hiw.toPreReset.unique hsw_inv.toPreReset
        subst heq
        have hf := (hsw_fr iw.stBid (by simp [StreamWit.ownedList, InflateWitness.ownedList])).1
        cases h0 : m0.blocks iw.stBid <;> simp [h0] at hm0b hf
  have hroG : ∀ b blk, m.blocks b = some blk → blk.kind = .global → blk.perm = .ro →
      m'.blocks b = m.blocks b := by
    intro b blk hbm hgl hro
    have hnt : ¬ TouchesBlock mr b := by
      rintro ⟨r, hr, hrb⟩; subst hrb
      obtain ⟨blk', hbm', hp'⟩ := hmr_rw r hr
      rw [hbm] at hbm'; cases hbm'; rw [hro] at hp'; cases hp'
    have hnm : ¬ mb b := by
      intro hmb
      obtain ⟨_, iw, _, hiw, _, rfl⟩ := hmb_eq b hmb
      obtain ⟨_, hhb, hhk, _⟩ := hiw.owned_heap iw.stBid (by simp [InflateWitness.ownedList])
      rw [hbm] at hhb; cases hhb; rw [hgl] at hhk; cases hhk
    exact heff.2.2.1 b (by simp [hbm]) hnt hnm id
  have hsw_old : ∀ p ∈ streamWits, StreamStateInv prog.tags gEnv m p.1 p.2.kind p.2 ∧ p.1 ∉ p.2.ownedList :=
    fun p hp => ⟨(hst p hp).1, fun hm => (hst p hp).2.1 ((hown p.1).mpr (mem_allOwnedList_of_stream hp hm))⟩
  have hsw_inv' : ∀ p ∈ streamWits,
      StreamStateInv prog.tags gEnv m' p.1 p.2.kind p.2 ∧ ¬ owned p.1 ∧
      (∀ ibw, p.2 = .inflateBack ibw → ¬ owned ibw.winBid) := by
    intro p hp
    obtain ⟨hp_inv, hp_not_own, hp_not_win⟩ := hst p hp
    by_cases hmb_p : ∃ y ∈ p.2.ownedList, mb y
    · rcases hmb_p with ⟨y, hy, hmby⟩
      obtain ⟨sb, iw, hhas, hiw, hiw', rfl⟩ := hmb_eq y hmby
      obtain ⟨_, _, sw, _, _, _, _, _, _, _, _, hk, hsw_inv, _, _, _⟩ := hInv.lookup_stream hhas
      cases sw with
      | deflate _ | inflateBack _ => cases hk
      | inflate iw0 =>
        have heq := hiw.toPreReset.unique hsw_inv.toPreReset; subst heq
        -- Find `(sb, .inflate iw)` in `streamWits`, which must equal `p` by `hnd_sflat`!
        have hmem_sb : (sb, .inflate iw) ∈ streamWits := by
          have hm' : (sb, .inflate) ∈ streamWits.map (fun q => (q.1, q.2.kind)) := hms ▸ hhas
          rcases List.mem_map.mp hm' with ⟨q, hq, hqeq⟩
          have hq1 : q.1 = sb := congrArg Prod.fst hqeq
          have hq2 : q.2.kind = .inflate := congrArg Prod.snd hqeq
          rcases q with ⟨qb, qw⟩; dsimp only at hq1 hq2; subst qb
          cases qw with
          | deflate _ | inflateBack _ => cases hq2
          | inflate iwq =>
            have hq_inv := (hst (sb, .inflate iwq) hq).1
            have := hq_inv.toPreReset.unique hiw.toPreReset; subst this; exact hq
        have hp_eq : p = (sb, .inflate iw) :=
          Classical.byContradiction fun hne => by
            have hdisj_p : ∀ z ∈ p.2.ownedList, z ∉ iw.ownedList := by
              clear hms hst hnd_all hdisj_sg hown hsw_old hmb_eq hnd_sw_fst
              induction streamWits with
              | nil => cases hp
              | cons hd tl ih =>
                rw [List.flatMap_cons] at hnd_sflat
                obtain ⟨_, hnd_tl, hd_disj⟩ := nodup_append_disj_aux hnd_sflat
                rcases List.mem_cons.mp hp with rfl | hpt <;> rcases List.mem_cons.mp hmem_sb with h0hd | h0tl
                · exact False.elim (hne h0hd.symm)
                · intro z hz hziw; exact hd_disj z hz (List.mem_flatMap.mpr ⟨(sb, .inflate iw), h0tl, hziw⟩)
                · subst h0hd; intro z hz hziw; exact hd_disj z hziw (List.mem_flatMap.mpr ⟨p, hpt, hz⟩)
                · exact ih hnd_tl hpt h0tl
            exact hdisj_p iw.stBid hy (by simp [InflateWitness.ownedList])
        subst hp_eq
        exact ⟨hiw', hp_not_own, fun _ h => by cases h⟩
    · have hp_in_v : (p.1, p.2.kind) ∈ v.streams := hms ▸ List.mem_map.mpr ⟨p, hp, rfl⟩
      have hp_ne_err : p.1 ≠ os.errnoBlk := stream_ne_errno_aux hInv hp_inv
      have hp_nmb : ¬ mb p.1 := fun hmb => by
        obtain ⟨sb, iw, hhas, hiw, _, hpeq⟩ := hmb_eq p.1 hmb
        obtain ⟨_, _, sw, _, _, _, _, _, _, _, _, hk, hsw_inv, _, hsw_own, _⟩ := hInv.lookup_stream hhas
        cases sw with
        | deflate _ | inflateBack _ => cases hk
        | inflate iw0 =>
          have := hiw.toPreReset.unique hsw_inv.toPreReset; subst this
          exact hp_not_own (hpeq ▸ hsw_own iw.stBid (by simp [StreamWit.ownedList, InflateWitness.ownedList]))
      have ownUnchanged : ∀ y ∈ p.2.ownedList,
          ¬ TouchesBlock mr y ∧ ¬ mb y ∧ ¬ False ∧ y ≠ os.errnoBlk ∧
          (os.strerrorBlk = some y → os.strerrorBlk = os.strerrorBlk) :=
        fun y hy => ⟨fun htr => hmr_not_own y htr ((hown y).mpr (mem_allOwnedList_of_stream hp hy)),
          fun hmy => hmb_p ⟨y, hy, hmy⟩, id,
          fun heq => (hInv.owned_heap_not_m0 ((hown y).mpr (mem_allOwnedList_of_stream hp hy))).2.2
            (heq.trans hBase.errnoBlkEq), fun _ => rfl⟩
      refine ⟨?_, hp_not_own, hp_not_win⟩
      rcases hmr_stream p.1 p.2.kind hp_in_v with untouched | fields
      · exact LocalEffect_to_ZlibInv_untouched_stream (LocalEffect.to_osLocalEffect heff)
          hp_inv (hsw_old p hp).2 ⟨untouched, hp_nmb, id, hp_ne_err, fun _ => rfl⟩
          ownUnchanged hroG (fun _ _ => ⟨id, fun _ => rfl⟩)
      · exact StreamStateInv.of_preserved_fields (LocalEffect.to_osLocalEffect heff)
          hp_inv fields ownUnchanged hroG (fun _ _ => ⟨id, fun _ => rfl⟩)
  have hgz_unt : ∀ gw ∈ gzWits, ∀ y ∈ gw.ownedList, ¬ TouchesBlock mr y ∧ ¬ mb y ∧ ¬ False ∧
      y ≠ os.errnoBlk ∧ (os.strerrorBlk = some y → os.strerrorBlk = os.strerrorBlk) := fun gw hgw =>
      (fun y hy => ⟨fun htr => hmr_not_own y htr ((hown y).mpr (mem_allOwnedList_of_gz hgw hy)),
        fun hmb => by
          obtain ⟨sb, iw, hhas, hiw, _, rfl⟩ := hmb_eq y hmb
          have hm' : (sb, .inflate) ∈ streamWits.map (fun q => (q.1, q.2.kind)) := hms ▸ hhas
          rcases List.mem_map.mp hm' with ⟨q, hq, hqeq⟩
          have hq1 : q.1 = sb := congrArg Prod.fst hqeq
          have hq2 : q.2.kind = .inflate := congrArg Prod.snd hqeq
          rcases q with ⟨qb, qw⟩; dsimp only at hq1 hq2; subst qb
          cases qw with
          | deflate _ | inflateBack _ => cases hq2
          | inflate iwq =>
            have := (hst (sb, .inflate iwq) hq).1.toPreReset.unique hiw.toPreReset; subst iwq
            exact hdisj_sg iw.stBid
              (List.mem_flatMap.mpr ⟨(sb, .inflate iw), hq, by simp [StreamWit.ownedList, InflateWitness.ownedList]⟩)
              (List.mem_flatMap.mpr ⟨gw, hgw, hy⟩),
        id,
        fun heq => (hInv.owned_heap_not_m0 ((hown y).mpr (mem_allOwnedList_of_gz hgw hy))).2.2
          (heq.trans hBase.errnoBlkEq),
        fun _ => rfl⟩)
  have hgz_inv' : ∀ gw ∈ gzWits, GzStateInv prog.tags gEnv m' gw := fun gw hgw =>
    LocalEffect_to_ZlibInv_untouched_gz (LocalEffect.to_osLocalEffect heff) (hgz gw hgw) (hgz_unt gw hgw) hroG
  exact LocalEffect_to_ZlibInv hInv heff hm0_ok streamWits gzWits hms hmg hnd_v hnd_all hown hsw_inv' hgz_inv'
    (fun gw hgw => hInv.gzSafe_untouched (LocalEffect.to_osLocalEffect heff) rfl
      (by rw [← hmg]; exact List.mem_map_of_mem hgw) (hgz gw hgw) (hgz_unt gw hgw _ (by simp [GzWitness.ownedList])))
    (fun gw hgw => hInv.gzRest_untouched (LocalEffect.to_osLocalEffect heff)
      (by rw [← hmg]; exact List.mem_map_of_mem hgw) (hgz gw hgw) (hgz_unt gw hgw _ (by simp [GzWitness.ownedList])))
    (noNewStreams (fun _ h => h))
    (Or.inl ⟨hmr_err, fun hm => by
      obtain ⟨_, iw, _, hiw, _, he⟩ := hmb_eq _ hm
      obtain ⟨blk, hb, hk, _⟩ := hiw.1
      obtain ⟨eblk, heb, _, _, _, hek⟩ := hInv.toBaseInv.errnoValid
      rw [he, hb] at heb; cases heb; rw [hk] at hek; cases hek⟩)

/-- Whole-block separation immediately supplies range separation for a user write. -/
theorem ZlibInv.mut_user_blocks
    {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {v : ClientView} {owned : BlockSet} {m m' : Mem} {os : OSState}
    {mr : List (BlockId × Nat × Nat)} {mb : BlockId → Prop}
    (hInv : ZlibInv prog gEnv m0 os0 v owned m os)
    (heff : LocalEffect m m' os os mr mb (fun _ => False) (fun _ => False))
    (hmr_rw : ∀ r ∈ mr, ∃ blk, m.blocks r.1 = some blk ∧ blk.perm = .rw)
    (hmr_not_own : ∀ b, TouchesBlock mr b → ¬ owned b)
    (hmr_not_stream : ∀ b k, (b, k) ∈ v.streams → ¬ TouchesBlock mr b)
    (hmb_eq : ∀ b, mb b → ∃ sb iw, (sb, .inflate) ∈ v.streams ∧
      InflateStateInv prog.tags gEnv m (.ptr sb 0) iw ∧
      InflateStateInv prog.tags gEnv m' (.ptr sb 0) iw ∧
      b = iw.stBid)
    (hmr_err : ¬ TouchesBlock mr os.errnoBlk) :
    ZlibInv prog gEnv m0 os0 v owned m' os := by
  exact ZlibInv.mut_user_ranges hInv heff hmr_rw hmr_not_own
    (fun b k hk => Or.inl (hmr_not_stream b k hk)) hmb_eq hmr_err

/-- Preserve `LibGlobalsOk` across a pure-range `LocalEffect` whose mutated ranges are all `.rw` blocks in `m`. -/
theorem LibGlobalsOk.of_localEffect_rw {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m m' : Mem} {os : OSState} {mr : List (BlockId × Nat × Nat)}
    (hlib : LibGlobalsOk prog gEnv m0 os0 m os)
    (heff : LocalEffect m m' os os mr (fun _ => False) (fun _ => False) (fun _ => False))
    (hrw : ∀ rg ∈ mr, ∃ blk, m.blocks rg.1 = some blk ∧ blk.perm = .rw) :
    LibGlobalsOk prog gEnv m0 os0 m' os := by
  refine LocalEffect.to_libGlobalsOk hlib heff fun b hb_some hne => ⟨?_, id, id⟩
  rintro ⟨rg, hrg, hrb⟩; subst b
  rcases Option.isSome_iff_exists.mp hb_some with ⟨blk0, hb0⟩
  have hro : blk0.perm = .ro := (hlib.2.1.1 rg.1 blk0 hb0 hne).1
  have hm_eq := hlib.2.2.roGlobals rg.1 hb_some hne
  obtain ⟨blk, hbm, hperm⟩ := hrw rg hrg
  rw [hb0] at hm_eq; rw [hm_eq] at hbm; cases hbm; rw [hro] at hperm; cases hperm

/-- Preserve `LibGlobalsOk` across a `LocalEffect` whose `mb` blocks are fresh from `m0` and `mr` blocks are `.rw`. -/
theorem LibGlobalsOk.of_localEffect_heaps {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m m' : Mem} {os : OSState} {mr : List (BlockId × Nat × Nat)} {mb alloced : BlockId → Prop}
    (hlib : LibGlobalsOk prog gEnv m0 os0 m os)
    (heff : LocalEffect m m' os os mr mb alloced (fun _ => False))
    (hmb_m0 : ∀ b, mb b → (m0.blocks b).isNone = true ∧ b ≠ os0.errnoBlk)
    (hrw : ∀ rg ∈ mr, ∃ blk, m.blocks rg.1 = some blk ∧ blk.perm = .rw) :
    LibGlobalsOk prog gEnv m0 os0 m' os := by
  refine LocalEffect.to_libGlobalsOk hlib heff fun b hb_some hne => ⟨?_, ?_, id⟩
  · rintro ⟨rg, hrg, hrb⟩; subst b
    rcases Option.isSome_iff_exists.mp hb_some with ⟨blk0, hb0⟩
    have hro : blk0.perm = .ro := (hlib.2.1.1 rg.1 blk0 hb0 hne).1
    have hm_eq := hlib.2.2.roGlobals rg.1 hb_some hne
    obtain ⟨blk, hbm, hperm⟩ := hrw rg hrg
    rw [hb0] at hm_eq; rw [hm_eq] at hbm; cases hbm; rw [hro] at hperm; cases hperm
  · intro hmb
    have hnone := (hmb_m0 b hmb).1
    rw [Option.isNone_iff_eq_none] at hnone; rw [hnone] at hb_some; cases hb_some

/-! ## 2. `syncsearch` (`vcFn` and `FrozenCallSpec`) -/

private def syncsearchAnn : AnnStmt :=
  annotateCStmt
    { loops := fun
        | 0 =>
          let Inv : SymState → Nat → SymState → Prop := fun s0 n s1 =>
            s1.mem = s0.mem ∧ s1.os = s0.os ∧ s1.stack = s0.stack ∧
            ∃ (havePtr bufPtr : Val) (len got next : BVU32),
              s0.regs.lookup "have" = some (havePtr, .ptr (.int .u32)) ∧
              s0.regs.lookup "buf" = some (bufPtr, .ptr (.const_ (.int .u8))) ∧
              s0.regs.lookup "len" = some (.int .u32 len, .int .u32) ∧
              ∃ got0 : BVU32, s0.regs.lookup "got" = some (.int .u32 got0, .int .u32) ∧
              s1.regs = [("next", .int .u32 next, .int .u32),
                         ("got", .int .u32 got, .int .u32),
                         ("len", .int .u32 len, .int .u32),
                         ("buf", bufPtr, .ptr (.const_ (.int .u8))),
                         ("have", havePtr, .ptr (.int .u32))] ∧
              next.toNat ≤ len.toNat ∧
              (got0.toNat ≤ 4 → got.toNat ≤ 4) ∧
              n = len.toNat - next.toNat
          let meas : SymState → Nat := fun s =>
            match s.regs.lookup "len", s.regs.lookup "next" with
            | some (.int .u32 len, _), some (.int .u32 next, _) => len.toNat - next.toNat
            | _, _ => 0
          some ⟨Inv, meas⟩
        | _ => none }
    inflateTU_fn_syncsearch.body

private theorem syncsearchAnn_erase :
    syncsearchAnn.erase = inflateTU_fn_syncsearch.body := by
  unfold syncsearchAnn
  exact erase_annotateCStmt _ inflateTU_fn_syncsearch.body

set_option maxHeartbeats 400000 in
theorem syncsearch_vcFn {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) :
    vcFn prog zlibPointerConfig (SpecEnv.empty prog zlibPointerConfig (zlibExt userExt))
      inflateTU_fn_syncsearch syncsearchAnn
      (SyncsearchPre prog gEnv m0 os0) (FrozenSyncsearchPost prog gEnv m0 os0) := by
  let _ := h
  rw [vcFn_nonVoid rfl rfl rfl]
  rintro m os _ _ _ ⟨hlib, havePtr, bufPtr, len, have0, rfl, htc, ⟨hb, hoff, rfl, hhave_rd⟩, hbuf_or⟩
  dsimp only [inflateTU_fn_syncsearch, syncsearchAnn, annotateCStmt, annotateCStmtAux,
    annotateCStmtListAux, fnEntryState, fnEntryPost,
    List.zip, List.zipWith, List.reverse, List.reverseAux, List.map]
  vc_zlib_env h
  -- Declarations: `unsigned got; unsigned next;`
  rw [vcStmt_eq_vcStmtGen, vcStmtGen_block_cons_mk, vcStmtListGen_cons_mk]
  simp only [List.contains_nil, Bool.false_eq_true, ↓reduceIte]
  rw [vcStmtGen_decl_mk, vcDeclList_reg_none_mk, vcDeclList_nil_mk]
  simp only [sizeofTy_int, alignofTy_int, ptrDiffLimit_val]
  refine ⟨by decide, by decide, rfl, ?_⟩
  rw [vcStmtListGen_cons_mk, vcStmtGen_decl_mk, vcDeclList_reg_none_mk, vcDeclList_nil_mk]
  simp only [sizeofTy_int, alignofTy_int, ptrDiffLimit_val]
  refine ⟨by decide, by decide, rfl, ?_⟩
  rcases htc with ⟨_, _, hblk0, hpeq, hhb0, hhp0, hhin0, hhal0⟩
  cases hpeq
  have h0_hoff : 0 ≤ hoff.toInt := (inBounds_iff.mp hhin0).1
  have hsz_hoff : hoff.toInt.toNat + 4 ≤ hblk0.size := by
    have h := (inBounds_iff.mp hhin0).2
    rw [sizeofTy_int] at h; exact h
  -- `got = *have; next = 0; while (next < len && got < 4) { ... }`
  vc_steps
  dsimp only [vcReadDerefPlace]
  rw [hhave_rd]
  vc_steps
  refine ⟨⟨hblk0, hhb0⟩, by simp [ValScalarTyped, CTy.unqual], ?_⟩
  vc_steps
  refine ⟨by simp [ValScalarTyped, CTy.unqual], vcStmtGen_whileLoop_intro ?_ ?_⟩
  · -- Init invariant
    exact ⟨rfl, rfl, rfl, .ptr hb hoff, bufPtr, len, have0, 0,
      rfl, rfl, rfl, have0, rfl, rfl, Nat.zero_le _, id, rfl⟩
  · -- Step invariant
    rintro n s1 ⟨hm1, hos1, hstk1, havePtr', bufPtr', len', got, next,
      hlu_h, hlu_b, hlu_l, got0, hlu_g0, hregs1, hle, hgot_le, hn_eq⟩
    dsimp only [RegEnv.lookup, List.lookup, beq_iff_eq] at hlu_h hlu_b hlu_l hlu_g0
    injection hlu_h with hh; injection hh with hh1 _; subst hh1
    injection hlu_b with hbu; injection hbu with hb1 _; subst hb1
    injection hlu_l with hl; injection hl with hl1 _; injection hl1 with _ hl2; subst hl2
    injection hlu_g0 with hg; injection hg with hg1 _; injection hg1 with _ hg2; subst hg2
    rcases s1 with ⟨regs1, stk1, m1, os1⟩
    dsimp only at hm1 hos1 hstk1 hregs1
    subst m1; subst os1; subst stk1; subst regs1
    by_cases hcond : next.toNat < len.toNat ∧ got.toNat < 4
    · -- Loop body runs!
      rcases hcond with ⟨hnext_lt, hgot_lt⟩
      have hlen_nz : len.toNat ≠ 0 := by omega
      rcases hbuf_or with hbad | ⟨hread_buf, _⟩
      · exact False.elim (hlen_nz hbad)
      rcases hread_buf with ⟨bb, boff, bblk, rfl, hbb, hbin, hbconcr⟩
      have hro_buf : ROByteBuf m bb boff.toInt.toNat (boff.toInt.toNat + len.toNat) :=
        ⟨bblk, hbb, Nat.le_add_right _ _, (inBounds_iff.mp hbin).2, fun i hlo hhi => by
          have := hbconcr (i - boff.toInt.toNat) (by omega)
          rwa [show boff.toInt.toNat + (i - boff.toInt.toNat) = i by omega] at this⟩
      have h0_boff : 0 ≤ boff.toInt := (inBounds_iff.mp hbin).1
      have hbnat_eq : (boff.toInt.toNat : Int) = boff.toInt := by omega
      have hnext_ptr : Sem.evalPtrAdd zlibPointerConfig prog.tags m (.ptr bb boff) (.const_ (.int .u8))
          (next.toNat : Int) = some (.ptr bb (Int64.ofInt (boff.toInt + next.toNat))) :=
        hro_buf.evalPtrAdd_nat hbnat_eq.symm (by omega) rfl
      have hoff_next : (Int64.ofInt (boff.toInt + next.toNat)).toInt = ((boff.toInt.toNat + next.toNat : Nat) : Int) := by
        have hlim := bblk.sizeLt; rw [ptrDiffLimit_val] at hlim
        have hszb := (inBounds_iff.mp hbin).2
        rw [int64_ofInt_toInt (by omega) (by omega)]; omega
      obtain ⟨byte0, hbyte_rd0⟩ := hro_buf.readByte (tags := prog.tags) (el := .const_ (.int .u8))
        hoff_next (by omega) (by omega) rfl
      obtain ⟨byteBv, hbyteBv_lt, hbyte_rd⟩ :
          ∃ byteBv : BitVec IntKind.u8.bits, byteBv.toNat < 256 ∧
            Sem.readVal prog.tags m bb (Int64.ofInt (boff.toInt + next.toNat)) (.const_ (.int .u8)) =
              some (.int .u8 byteBv) :=
        ⟨byte0.toBitVec, byte0.toBitVec.isLt, hbyte_rd0⟩
      refine vcExprR_logAnd_true ?_ ?_
      · vc_steps
        rw [decide_eq_true (by omega)]
        exact ⟨(1 : BV32) ≠ 0, rfl, by decide⟩
      · vc_steps
        rw [show (BitVec.ofInt IntKind.u32.bits (BitVec.ofInt IntKind.i32.bits 4).toInt).toNat = 4 from by decide,
          decide_eq_true (by omega)]
        refine ⟨fun _ => ?_, fun hc => False.elim (hc (by decide))⟩
        refine ⟨fun _ => ?_, fun hc => False.elim (hc (by decide))⟩
        -- Body: `if ((int)(buf[next]) == (got < 2 ? 0 : 0xff)) got++; else if (buf[next]) got = 0; else got = 4 - got; next++;`
        have hnext1_lt : next.toNat + 1 < 2 ^ 32 := by
          have : len.toNat < 2 ^ 32 := len.isLt; omega
        have hnext_inc : (next + BitVec.ofInt IntKind.u32.bits (BitVec.ofInt IntKind.i32.bits 1).toInt).toNat =
            next.toNat + 1 := by
          rw [show BitVec.ofInt IntKind.u32.bits (BitVec.ofInt IntKind.i32.bits 1).toInt = 1 from by decide,
            BitVec.toNat_add, show (1 : BitVec IntKind.u32.bits).toNat = 1 from by decide]
          dsimp only [IntKind.bits]; exact Nat.mod_eq_of_lt hnext1_lt
        have hgot_inc : (got + BitVec.ofInt IntKind.u32.bits (BitVec.ofInt IntKind.i32.bits 1).toInt).toNat =
            got.toNat + 1 := by
          rw [show BitVec.ofInt IntKind.u32.bits (BitVec.ofInt IntKind.i32.bits 1).toInt = 1 from by decide,
            BitVec.toNat_add, show (1 : BitVec IntKind.u32.bits).toNat = 1 from by decide]
          dsimp only [IntKind.bits]
          exact Nat.mod_eq_of_lt (show got.toNat + 1 < 2 ^ 32 by omega)
        have h4mgot_toNat : (BitVec.ofInt IntKind.u32.bits (BitVec.ofInt IntKind.i32.bits 4).toInt - got).toNat =
            4 - got.toNat := by
          rw [show BitVec.ofInt IntKind.u32.bits (BitVec.ofInt IntKind.i32.bits 4).toInt = 4 from by decide,
            BitVec.toNat_sub_of_le (BitVec.le_def.mpr (show got.toNat ≤ (4 : BitVec IntKind.u32.bits).toNat by
              rw [show (4 : BitVec IntKind.u32.bits).toNat = 4 from by decide]; omega)),
            show (4 : BitVec IntKind.u32.bits).toNat = 4 from by decide]
        have hbyte_i32 : (BitVec.ofInt IntKind.i32.bits (byteBv.toNat : Int)).toInt =
            (byteBv.toNat : Int) := by
          dsimp only [IntKind.bits]
          rw [BitVec.toInt_ofInt, Int.bmod_eq_of_le (by omega) (by omega)]
        vc_steps
        rw [hnext_ptr]
        dsimp only [vcReadHeapPlace, isNonAggRvalTy, CTy.unqual]
        refine ⟨rfl, ⟨bblk, hbb⟩, (fun _ h => by cases h), ?_⟩
        rw [hbyte_rd]
        vc_steps
        -- Ternary `(got < 2 ? 0 : 0xff)`
        by_cases hlt2 : got.toNat < 2
        · rw [show (BitVec.ofInt IntKind.u32.bits (BitVec.ofInt IntKind.i32.bits 2).toInt).toNat = 2 from by decide,
            decide_eq_true (by omega)]
          simp only [↓reduceIte]
          refine ⟨fun _ => ?_, fun hc => False.elim (hc (by decide))⟩
          vc_steps
          simp only [hbyte_i32]
          refine ⟨fun hmatch => ?_, fun hnomatch => ?_⟩
          · -- `got++ ; next++`
            vc_steps
            refine ⟨⟨_, rfl⟩, ⟨_, rfl⟩,
              by rw [hnext_inc]; omega,
              .ptr hb hoff, .ptr bb boff, len, _, _,
              rfl, rfl, rfl, have0, rfl, rfl, by rw [hnext_inc]; omega,
              fun _ => by rw [hgot_inc]; omega, by rw [hnext_inc]⟩
          · -- `else if (buf[next]) got = 0; else got = 4 - got; next++;`
            vc_steps
            rw [hnext_ptr]
            dsimp only [vcReadHeapPlace, isNonAggRvalTy, CTy.unqual]
            refine ⟨rfl, ⟨bblk, hbb⟩, (fun _ h => by cases h), ?_⟩
            rw [hbyte_rd]
            vc_steps
            refine ⟨fun _ => ?_, fun _ => ?_⟩
            · vc_steps
              refine ⟨⟨_, rfl⟩, ⟨_, rfl⟩,
                by rw [hnext_inc]; omega,
                .ptr hb hoff, .ptr bb boff, len, _, _,
                rfl, rfl, rfl, have0, rfl, rfl, by rw [hnext_inc]; omega,
                fun _ => by decide, by rw [hnext_inc]⟩
            · vc_steps
              refine ⟨⟨_, rfl⟩, ⟨_, rfl⟩,
                by rw [hnext_inc]; omega,
                .ptr hb hoff, .ptr bb boff, len, _, _,
                rfl, rfl, rfl, have0, rfl, rfl, by rw [hnext_inc]; omega,
                fun _ => by rw [h4mgot_toNat]; omega, by rw [hnext_inc]⟩
        · rw [show (BitVec.ofInt IntKind.u32.bits (BitVec.ofInt IntKind.i32.bits 2).toInt).toNat = 2 from by decide,
            decide_eq_false (by omega)]
          simp only [Bool.false_eq_true, ↓reduceIte]
          refine ⟨fun hc => False.elim (hc rfl), fun _ => ?_⟩
          vc_steps
          simp only [hbyte_i32]
          refine ⟨fun _ => ?_, fun _ => ?_⟩
          · vc_steps
            refine ⟨⟨_, rfl⟩, ⟨_, rfl⟩,
              by rw [hnext_inc]; omega,
              .ptr hb hoff, .ptr bb boff, len, _, _,
              rfl, rfl, rfl, have0, rfl, rfl, by rw [hnext_inc]; omega,
              fun _ => by rw [hgot_inc]; omega, by rw [hnext_inc]⟩
          · vc_steps
            rw [hnext_ptr]
            dsimp only [vcReadHeapPlace, isNonAggRvalTy, CTy.unqual]
            refine ⟨rfl, ⟨bblk, hbb⟩, (fun _ h => by cases h), ?_⟩
            rw [hbyte_rd]
            vc_steps
            refine ⟨fun _ => ?_, fun _ => ?_⟩
            · vc_steps
              refine ⟨⟨_, rfl⟩, ⟨_, rfl⟩,
                by rw [hnext_inc]; omega,
                .ptr hb hoff, .ptr bb boff, len, _, _,
                rfl, rfl, rfl, have0, rfl, rfl, by rw [hnext_inc]; omega,
                fun _ => by decide, by rw [hnext_inc]⟩
            · vc_steps
              refine ⟨⟨_, rfl⟩, ⟨_, rfl⟩,
                by rw [hnext_inc]; omega,
                .ptr hb hoff, .ptr bb boff, len, _, _,
                rfl, rfl, rfl, have0, rfl, rfl, by rw [hnext_inc]; omega,
                fun _ => by rw [h4mgot_toNat]; omega, by rw [hnext_inc]⟩
    · -- Loop exits! (`next = len ∨ got ≥ 4`)
      have hpost_after :
          vcAssignPlaceFinish prog zlibPointerConfig .eq
            { regs := [("next", .int .u32 next, .int .u32),
                       ("got", .int .u32 got, .int .u32),
                       ("len", .int .u32 len, .int .u32),
                       ("buf", bufPtr, .ptr (.const_ (.int .u8))),
                       ("have", .ptr hb hoff, .ptr (.int .u32))],
              stack := [], mem := m, os := os }
            [] [] hb hoff (.int .u32) (.int .u32 got) (.int .u32)
            (fun _ _ s3 _ _ =>
              vcStmtListGen true prog zlibPointerConfig (SpecEnv.empty prog zlibPointerConfig (zlibExt userExt)).toContracts
                gEnv (.int .u32)
                { normal := fun s' =>
                    FrozenSyncsearchPost prog gEnv m0 os0 m os [.ptr hb hoff, bufPtr, .int .u32 len] Val.undef
                      (s'.exitBlock 3 0).exitFn (s'.exitBlock 3 0).os,
                  onBreak := fun _ => False, onContinue := fun _ => False,
                  onReturn := fun rv m' os' =>
                    FrozenSyncsearchPost prog gEnv m0 os0 m os [.ptr hb hoff, bufPtr, .int .u32 len] rv m' os' }
                s3 [AnnStmt.returnStmt (some (.var "next"))]) := by
        have hlen_enc : (Mem.encodeInt .u32 got).length = 4 := by rw [encodeInt_length]; rfl
        have hin4 : Mem.inBounds hblk0 hoff (Mem.encodeInt .u32 got).length = true := by
          rw [hlen_enc]; simpa [sizeofTy_int, IntKind.bytes, IntKind.bits] using hhin0
        obtain ⟨m', hwb⟩ := writeBytes_eq_some hhb0 hhp0 hin4
        have hal0 : Mem.isAligned hblk0 hoff IntKind.u32.align = true := by
          simpa [alignofTy_int] using hhal0
        have hbv_got : BitVec.ofInt IntKind.u32.bits (got.toNat : Int) = got := by
          dsimp [IntKind.bits]
          exact (BitVec.ofNat_toNat _ got).trans (BitVec.setWidth_eq got)
        have hwr : Sem.writeVal m hb hoff (.int .u32) (.int .u32 got) = some m' := by
          unfold Sem.writeVal
          simp only [CTy.isConst, Bool.not_false, CTy.unqual, CTy.intKind?, hhb0, hal0,
            valAsInt?, IntKind.signed, Bool.false_eq_true, ↓reduceIte, guard, bind, Option.bind, hbv_got]
          exact hwb
        refine ⟨⟨hblk0, hhb0⟩, (fun _ h => by cases h), ?_⟩
        dsimp only [Sem.assignOpToBin?, vcCast, vcPureCast?, Sem.castVal, CTy.isVoid, CTy.unqual,
          CTy.intKind?, Sem.ofIntCast, valIntNum, IntKind.signed]
        simp only [Bool.false_eq_true, ↓reduceIte, hbv_got]
        refine ⟨by simp [ValScalarTyped, CTy.unqual], ?_⟩
        rw [hwr]
        vc_steps
        -- Extract `LocalEffect` from `writeBytes_spec`!
        obtain ⟨hnext_eq, hoth_eq, _, _, hblk', hb0', _, _, hbm', hwa⟩ := writeBytes_spec hwb
        rw [hhb0] at hb0'; cases hb0'
        have hmeta := hwa.1
        have heff : LocalEffect m m' os os [(hb, hoff.toInt.toNat, hoff.toInt.toNat + 4)]
            (fun _ => False) (fun _ => False) (fun _ => False) := by
          refine ⟨by rw [hnext_eq]; exact Nat.le_refl _, rfl, ?_, ?_, fun _ h => False.elim h, ?_⟩
          · intro x _ hnt _ _
            have hne : x ≠ hb := fun heq => hnt ⟨(hb, hoff.toInt.toNat, hoff.toInt.toNat + 4), .head _, heq.symm⟩
            exact hoth_eq x hne
          · intro x blk hx htm _
            rcases htm with ⟨r, hr, hrb⟩ | hf
            · simp at hr; subst hr; subst hrb
              rw [hhb0] at hx; cases hx
              refine ⟨hblk', hbm', hmeta, fun _ i hni => ?_⟩
              rw [hwa.2 i, ite_eq_right_iff.mpr (fun ⟨h1, h2⟩ => False.elim (by
                rw [hlen_enc] at h2
                exact hni ⟨(hb, hoff.toInt.toNat, hoff.toInt.toNat + 4), .head _, rfl, h1, h2⟩))]
            · exact False.elim hf
          · intro x blk hn hs
            by_cases hxb : x = hb
            · subst hxb; rw [hhb0] at hn; cases hn
            · rw [hoth_eq x hxb, hn] at hs; cases hs
        have hgot_rd : Sem.readVal prog.tags m' hb hoff (.int .u32) = some (.int .u32 got) :=
          readVal_writeVal_same_int prog.tags hhb0 hwr
        have hlib' : LibGlobalsOk prog gEnv m0 os0 m' os := by
          refine LibGlobalsOk.of_localEffect_rw hlib heff ?_
          rintro r hr; simp at hr; subst hr; exact ⟨hblk0, hhb0, hhp0⟩
        refine ⟨⟨rfl, hlib', .ptr hb hoff, bufPtr, len, hb, hoff, got, next,
          rfl, rfl, rfl, hle, hgot_rd,
          fun have0' hrv' hle4 => by
            rw [hhave_rd] at hrv'; injection hrv' with hv; injection hv with _ hbv; subst hbv
            exact hgot_le hle4,
          LocalEffect.to_framePreserved heff
            (fun b _ hna => ⟨by rintro ⟨r, hr, hrb⟩; simp at hr; subst hr; exact hna hrb.symm, id, id⟩)
            (fun _ _ _ => id),
          ⟨by rw [hnext_eq]; exact Nat.le_refl _, fun b blk hbm hk => ⟨by
            intro hne; rw [hoth_eq b hne, hbm],
            by by_cases hxb : b = hb
               · subst hxb; rw [hhb0] at hbm; cases hbm; exact ⟨hblk', hbm', hmeta.2.2.2.1.trans hk⟩
               · exact ⟨blk, (hoth_eq b hxb).trans hbm, hk⟩⟩⟩,
          LocalEffect.to_noHeapLeak heff (fun _ h => False.elim h)⟩,
          hb, hoff, rfl, heff⟩
      by_cases hlt : next.toNat < len.toNat
      · have hge4 : ¬ got.toNat < 4 := fun h4 => hcond ⟨hlt, h4⟩
        refine vcExprR_logAnd_true ?_ ?_
        · vc_steps; rw [decide_eq_true (by omega)]; exact ⟨(1 : BV32) ≠ 0, rfl, by decide⟩
        · vc_steps
          rw [show (BitVec.ofInt IntKind.u32.bits (BitVec.ofInt IntKind.i32.bits 4).toInt).toNat = 4 from by decide,
            decide_eq_false (by omega)]
          refine ⟨fun hc => False.elim (hc rfl), fun _ => ?_⟩
          refine ⟨fun hc => False.elim (hc rfl), fun _ => ?_⟩
          vc_steps; exact hpost_after
      · refine vcExprR_logAnd_false ?_
        vc_steps
        rw [decide_eq_false (by omega)]
        refine ⟨(0 : BV32) ≠ 0, rfl, fun hc => hc rfl, fun hc => False.elim (hc rfl), fun _ => ?_⟩
        vc_steps; exact hpost_after

/-- Frozen internal spec for `syncsearch` matching `FrozenInflateInternalSpecs.syncsearch`! -/
noncomputable def syncsearch_frozenSpec {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) :
    FrozenCallSpec prog zlibPointerConfig (zlibExt userExt)
      inflateTU_fn_syncsearch
      (SyncsearchPre prog gEnv m0 os0) (FrozenSyncsearchPost prog gEnv m0 os0) :=
  FrozenCallSpec.of_vcFn_localEffect (SpecEnv.empty prog zlibPointerConfig (zlibExt userExt))
    inflateTU_fn_syncsearch syncsearchAnn
    (SyncsearchPre prog gEnv m0 os0) (FrozenSyncsearchPost prog gEnv m0 os0)
    h.prog_fns_syncsearch syncsearchAnn_erase
    (fun p hp => by simp [inflateTU_fn_syncsearch] at hp; rcases hp with rfl | rfl | rfl <;> rfl)
    (Or.inl rfl)
    (by
      rintro m_clean m m' os os' args rv bs hslot
        ⟨_, hp0, bp0, len0, _, rfl, ⟨hb0, ho0, hblk0, hpeq, hhb0, _⟩, _⟩
        ⟨_, hb1, ho1, hhd1, heff⟩
      subst hpeq; simp only [List.head?, Option.some.injEq] at hhd1
      injection hhd1 with h1 h2; subst h1 h2
      refine ⟨_, _, _, _, heff, fun x hx => ⟨?_, id⟩⟩
      rintro ⟨r, hr, hrx⟩; simp at hr; subst hr; rw [← hrx] at hx
      exact hslot.not_mem_of_some hhb0 hx)
    (by
      rintro m0' m1 m2 os0' os' args rv hle hblks
        ⟨⟨hos, hlib, hp, bp, len, hb, ho, have', r, hargs, hpeq, hret, hle_r, hrd, hle4, hfp, hsp, hnhl⟩,
         hb1, ho1, hhd1, heff⟩
      exact ⟨⟨hos, LibGlobalsOk.congr_blocks hblks hlib, hp, bp, len, hb, ho, have', r,
        hargs, hpeq, hret, hle_r, by rwa [readVal_eq_of_blocks_eq prog.tags (hblks hb)], hle4,
        FramePreserved.congr_blocks_right hblks hfp,
        StackPostPreserved.congr_blocks_right hle hblks hsp,
        NoHeapLeak.congr_blocks_right hblks hnhl⟩,
        hb1, ho1, hhd1, heff.post_ext hle hblks⟩)
    (by
      rintro m_clean m os args bs hslot ⟨hlib, hp, bp, len, have0, rfl, htc, ⟨hb, ho, rfl, hrd⟩, hbuf⟩
      rcases htc with ⟨_, _, hblk, hpeq, hhb, hhp, hhin, hhal⟩; cases hpeq
      have hnb := hslot.not_mem_of_some hhb
      refine ⟨hslot.libGlobalsOk hlib, .ptr hb ho, bp, len, have0, rfl,
        ⟨hb, ho, hblk, rfl, hslot.blocks_eq_of_some hhb, hhp, hhin, hhal⟩,
        ⟨hb, ho, rfl, by rwa [readVal_eq_of_blocks_eq prog.tags (hslot.agree hb hnb)]⟩,
        hbuf.imp id fun ⟨hread, hdisj⟩ => ⟨hslot.readable hread, hdisj⟩⟩)
    (by
      rintro m_clean m m_after os os' args rv bs hslot _
        ⟨hlib_c, hp0, bp0, len0, have0, rfl, ⟨hb0, ho0, hblk0, hpeq0, hhb0, _⟩, _⟩
        ⟨⟨hos, hlib_a, hp1, bp1, len1, hb1, ho1, have', r, hargs1, hpeq1, hret, hle_r, hrd, hle4, _, _, hnhl⟩,
         hb2, ho2, hhd2, heff⟩
      subst hpeq0; injection hargs1 with ha1 hrest; injection hrest with ha2 hrest2
      injection hrest2 with ha3; subst ha1 ha2; injection ha3 with _ hlen_eq; subst hlen_eq
      injection hpeq1 with h1 h2; subst h1 h2
      simp only [List.head?, Option.some.injEq] at hhd2; injection hhd2 with h3 h4; subst h3 h4
      have hnb := hslot.not_mem_of_some hhb0
      have hdh := dropBlks_blocks_not_mem m_after bs hnb
      have heff_d := heff.post_drop hslot (fun _ _ h => False.elim h)
      refine ⟨⟨hos, hslot.drop_libGlobalsOk hlib_c hlib_a, .ptr hb0 ho0, bp0, len0, hb0, ho0, have', r,
        rfl, rfl, hret, hle_r, by rwa [readVal_eq_of_blocks_eq prog.tags hdh],
        fun h0 hrv0 hle4_0 => hle4 h0 (by rwa [readVal_eq_of_blocks_eq prog.tags (hslot.agree hb0 hnb)]) hle4_0,
        LocalEffect.to_framePreserved heff_d
          (fun b _ hna => ⟨by rintro ⟨r, hr, hrb⟩; simp at hr; subst hr; exact hna hrb.symm, id, id⟩)
          (fun _ _ _ => id),
        ⟨heff_d.1, fun b blk hbm hk => ⟨fun hne => heff_d.2.2.1 b (by simp [hbm])
            (by rintro ⟨r, hr, hrb⟩; simp at hr; subst hr; exact hne hrb.symm) id id |>.trans hbm,
          by by_cases hxb : b = hb0
             · subst b
               obtain ⟨blk', hbm', hmeta, _⟩ := heff_d.2.2.2.1 hb0 blk hbm (Or.inl ⟨_, .head _, rfl⟩) id
               exact ⟨blk', hbm', hmeta.2.2.2.1.trans hk⟩
             · exact ⟨blk, (heff_d.2.2.1 b (by simp [hbm])
                 (by rintro ⟨r, hr, hrb⟩; simp at hr; subst hr; exact hxb hrb.symm) id id).trans hbm, hk⟩⟩⟩,
        hslot.drop_noHeapLeak hnhl⟩,
        hb0, ho0, rfl, heff_d⟩)
    (syncsearch_vcFn h userExt)

/-! ## 3. Shared `LocalEffect` / `CodeTableValid` / `InflateStateInv` Helpers & `updatewindow` -/

theorem LocalEffect.trans_symHeap1_st
    {m m1 m2 : Mem} {os : OSState} {iw : InflateWitness} {alloc1 : BlockId → Prop}
    (h1 : LocalEffect m m1 os os [] (fun b => b ∈ iw.ownedList) alloc1 (fun _ => False))
    (h2 : LocalEffect m1 m2 os os [(iw.stBid, 0, 8328)] (fun _ => False) (fun _ => False) (fun _ => False))
    (halloc_none : ∀ b, alloc1 b → (m.blocks b).isNone = true) :
    LocalEffect m m2 os os [] (fun b => b ∈ iw.ownedList) alloc1 (fun _ => False) := by
  have hr := h1.trans h2
  rcases hr with ⟨hn, _, hp, hm, _, hal⟩
  refine ⟨hn, rfl, ?_, ?_, fun _ h => False.elim h, ?_⟩
  · intro x hs _ hnm _
    exact hp x hs
      (by rintro ⟨r, hr, hrb⟩; simp at hr; subst hr; exact hnm (hrb ▸ by simp [InflateWitness.ownedList]))
      (by rintro (h | h | ⟨_, h⟩); exact hnm h; exact False.elim h;
          have hn0 := halloc_none x h; rw [Option.isNone_iff_eq_none] at hn0; rw [hn0] at hs; cases hs)
      (by rintro (h | ⟨h, _⟩) <;> exact False.elim h)
  · intro x bx hbx htm _
    obtain ⟨bx', hbx', hmeta, _⟩ := hm x bx hbx (htm.imp (fun h => False.elim (touchesBlock_nil x h)) Or.inl)
      (by rintro (h | ⟨h, _⟩) <;> exact False.elim h)
    exact ⟨bx', hbx', hmeta, fun hnm => False.elim (hnm (htm.elim (fun h => False.elim (touchesBlock_nil x h)) id))⟩
  · intro x bx hnx hs2
    obtain ⟨hg, hlt, hdisj⟩ := hal x bx hnx hs2
    exact ⟨hg, hlt, hdisj.imp id fun ⟨ha, hk, hp'⟩ => ⟨by rcases ha with ⟨h, _⟩ | h; exact h; exact False.elim h, hk, hp'⟩⟩

theorem LocalEffect.step_mut_mb_or_alloc
    {m m1 m2 : Mem} {os : OSState}
    {mr : List (BlockId × Nat × Nat)} {mb alloced freed : BlockId → Prop}
    {wb : BlockId} {blk1 blk2 : Block}
    (h1 : LocalEffect m m1 os os mr mb alloced freed)
    (hwb_ok : mb wb ∨ (m.blocks wb = none ∧ alloced wb))
    (hnf : ¬ freed wb)
    (hle : m1.nextBlock ≤ m2.nextBlock)
    (hoth : ∀ x, x ≠ wb → m2.blocks x = m1.blocks x)
    (hb1 : m1.blocks wb = some blk1)
    (hb2 : m2.blocks wb = some blk2)
    (hmeta : BlockMetaEq blk1 blk2) :
    LocalEffect m m2 os os mr mb alloced freed := by
  rcases h1 with ⟨hn1, _, hp1, hm1, hfr1, hal1⟩
  refine ⟨Nat.le_trans hn1 hle, rfl, ?_, ?_, ?_, ?_⟩
  · intro x hs hnt hnm hnf_x
    have hne : x ≠ wb := by
      intro heq; subst x
      rcases hwb_ok with hmb | ⟨hnone, _⟩
      · exact hnm hmb
      · rw [hnone] at hs; cases hs
    exact (hoth x hne).trans (hp1 x hs hnt hnm hnf_x)
  · intro x blk hbm htm hnf_x
    obtain ⟨blk1', hbm1', hmeta1, hbytes1⟩ := hm1 x blk hbm htm hnf_x
    by_cases hxw : x = wb
    · subst x
      rw [hb1] at hbm1'; cases hbm1'
      have hmb_w : mb wb := by
        rcases hwb_ok with h | ⟨hnone, _⟩
        · exact h
        · rw [hnone] at hbm; cases hbm
      exact ⟨blk2, hb2, hmeta1.trans hmeta, fun hnm => False.elim (hnm hmb_w)⟩
    · exact ⟨blk1', (hoth x hxw).trans hbm1', hmeta1, hbytes1⟩
  · intro x hfx
    obtain ⟨blk, hbm, hk, hnone1⟩ := hfr1 x hfx
    have hne : x ≠ wb := fun heq => hnf (heq ▸ hfx)
    exact ⟨blk, hbm, hk, (hoth x hne).trans hnone1⟩
  · intro x blk hn hs2
    by_cases hxw : x = wb
    · subst x
      rw [hb2] at hs2; cases hs2
      obtain ⟨hg1, hlt1, hdisj⟩ := hal1 wb blk1 hn hb1
      refine ⟨hg1, Nat.lt_of_lt_of_le hlt1 hle, hdisj.imp
        (fun ⟨hk, hp⟩ => ⟨hmeta.2.2.2.1.trans hk, hmeta.2.2.1.trans hp⟩)
        (fun ⟨ha, hk, hp⟩ => ⟨ha, hmeta.2.2.2.1.trans hk, hmeta.2.2.1.trans hp⟩)⟩
    · rw [hoth x hxw] at hs2
      obtain ⟨hg1, hlt1, hdisj⟩ := hal1 x blk hn hs2
      exact ⟨hg1, Nat.lt_of_lt_of_le hlt1 hle, hdisj⟩

theorem LocalEffect.step_alloc_heap
    {m m1 m2 : Mem} {os : OSState}
    {mr : List (BlockId × Nat × Nat)} {mb alloced freed : BlockId → Prop}
    {bid : BlockId} {blk : Block}
    (h1 : LocalEffect m m1 os os mr mb alloced freed)
    (hnone1 : m1.blocks bid = none)
    (hge1 : m1.nextBlock ≤ bid)
    (hnext2 : m2.nextBlock = bid + 1)
    (hsome2 : m2.blocks bid = some blk)
    (hk : blk.kind = .heap) (hp : blk.perm = .rw)
    (hoth : ∀ x, x ≠ bid → m2.blocks x = m1.blocks x) :
    LocalEffect m m2 os os mr mb (fun x => alloced x ∨ x = bid) freed := by
  let _ := hnone1
  rcases h1 with ⟨hn1, _, hp1, hm1, hfr1, hal1⟩
  have hlt_bid : bid < m2.nextBlock := by rw [hnext2]; exact Nat.lt_succ_self _
  have hle12 : m1.nextBlock ≤ m2.nextBlock := Nat.le_of_lt (Nat.lt_of_le_of_lt hge1 hlt_bid)
  have hnone0 : m.blocks bid = none := by
    cases h0 : m.blocks bid with
    | none => rfl
    | some blk0 =>
      exact absurd (Nat.lt_of_lt_of_le (lt_nextBlock_of_some h0) (Nat.le_trans hn1 hge1)) (Nat.lt_irrefl _)
  refine ⟨Nat.le_trans hn1 hle12, rfl, ?_, ?_, ?_, ?_⟩
  · intro x hs hnt hnm hnf
    have hne : x ≠ bid := fun heq => by subst x; rw [hnone0] at hs; cases hs
    exact (hoth x hne).trans (hp1 x hs hnt hnm hnf)
  · intro x bx hbm htm hnf
    have hne : x ≠ bid := fun heq => by subst x; rw [hnone0] at hbm; cases hbm
    obtain ⟨bx', hbx', hmeta, hbytes⟩ := hm1 x bx hbm htm hnf
    exact ⟨bx', (hoth x hne).trans hbx', hmeta, hbytes⟩
  · intro x hfx
    obtain ⟨bx, hbm, hkx, hn1x⟩ := hfr1 x hfx
    have hne : x ≠ bid := fun heq => by subst x; rw [hnone0] at hbm; cases hbm
    exact ⟨bx, hbm, hkx, (hoth x hne).trans hn1x⟩
  · intro x bx hnx hs2
    by_cases hxb : x = bid
    · subst x; rw [hsome2] at hs2; cases hs2
      exact ⟨Nat.le_trans hn1 hge1, hlt_bid, Or.inr ⟨Or.inr rfl, hk, hp⟩⟩
    · rw [hoth x hxb] at hs2
      obtain ⟨hg, hlt, hdisj⟩ := hal1 x bx hnx hs2
      exact ⟨hg, Nat.lt_of_lt_of_le hlt hle12, hdisj.imp id fun ⟨ha, h1k, h1p⟩ => ⟨Or.inl ha, h1k, h1p⟩⟩

theorem readVal_int_congr_bytes {tags : TypeEnv} {m1 m2 : Mem}
    {b1 b2 : BlockId} {off1 off2 : Int64} {k : IntKind}
    {blk1 blk2 : Block}
    (hb1 : m1.blocks b1 = some blk1) (hb2 : m2.blocks b2 = some blk2)
    (hin2 : Mem.inBounds blk2 off2 (sizeofTy tags (.int k)) = true)
    (hal2 : Mem.isAligned blk2 off2 (alignofTy tags (.int k)) = true)
    (hbytes : ∀ i < sizeofTy tags (.int k), blk2.bytes (off2.toInt.toNat + i) = blk1.bytes (off1.toInt.toNat + i))
    {v : Val} (hrd1 : Sem.readVal tags m1 b1 off1 (.int k) = some v) :
    Sem.readVal tags m2 b2 off2 (.int k) = some v := by
  rw [sizeofTy_int] at hin2 hbytes
  rw [alignofTy_int] at hal2
  unfold Sem.readVal at hrd1 ⊢
  simp only [CTy.unqual, CTy.intKind?, hb1, hb2, hal2, ↓reduceIte, bind, Option.bind, guard, pure, Pure.pure] at hrd1 ⊢
  cases hal1 : Mem.isAligned blk1 off1 k.align
  · simp [hal1] at hrd1
  · simp only [hal1, ↓reduceIte] at hrd1
    cases hrb1 : m1.readBytes b1 off1 k.bytes with
    | none => simp [hrb1] at hrd1
    | some bs1 =>
      rw [hrb1] at hrd1
      obtain ⟨blk1', hmb1, hin1, _, _⟩ := readBytes_spec hrb1
      rw [hb1] at hmb1; injection hmb1 with hbeq; subst hbeq
      rw [readBytes_of_bounds hb1 hin1] at hrb1
      injection hrb1 with hbs1; subst hbs1
      have hrb2 : m2.readBytes b2 off2 k.bytes =
          some ((List.range k.bytes).map fun i => blk1.bytes (off1.toInt.toNat + i)) := by
        rw [readBytes_of_bounds hb2 hin2]
        congr 1; apply List.map_congr_left
        intro i hi; exact hbytes i (List.mem_range.mp hi)
      rw [hrb2]; simpa using hrd1

theorem codeTableValid_transfer {tags : TypeEnv} {m1 m2 : Mem}
    {b1 b2 : BlockId} {off1 off2 : Int64} {root count : Nat} {isDist : Bool}
    {blk1 blk2 : Block}
    (hct : CodeTableValid tags m1 (.ptr b1 off1) root count isDist)
    (hb1 : m1.blocks b1 = some blk1) (hb2 : m2.blocks b2 = some blk2)
    (hin2 : Mem.inBounds blk2 off2 (4 * count) = true)
    (hal2 : Mem.isAligned blk2 off2 2 = true)
    (hbytes : ∀ j < 4 * count, blk2.bytes (off2.toInt.toNat + j) = blk1.bytes (off1.toInt.toNat + j)) :
    CodeTableValid tags m2 (.ptr b2 off2) root count isDist := by
  rcases hct with ⟨hr1, hr2, hc1, hc2, b1', off1', blk1', hpeq, hb1', hin1, hal1, hslots⟩
  injection hpeq with h1 h2; subst h1 h2
  rw [hb1] at hb1'; cases hb1'
  have h0_1 : 0 ≤ off1.toInt := (inBounds_iff.mp hin1).1
  have hsz_1 : off1.toInt.toNat + 4 * count ≤ blk1.size := (inBounds_iff.mp hin1).2
  have hlim_1 := blk1.sizeLt; rw [ptrDiffLimit_val] at hlim_1
  have h0_2 : 0 ≤ off2.toInt := (inBounds_iff.mp hin2).1
  have hsz_2 : off2.toInt.toNat + 4 * count ≤ blk2.size := (inBounds_iff.mp hin2).2
  have hlim_2 := blk2.sizeLt; rw [ptrDiffLimit_val] at hlim_2
  have hal2_even : (blk2.baseAddr.toNat + off2.toInt.toNat) % 2 = 0 := by
    simpa [Mem.isAligned, h0_2] using hal2
  refine ⟨hr1, hr2, hc1, hc2, b2, off2, blk2, rfl, hb2, hin2, hal2, fun i hi => ?_⟩
  rcases hslots i hi with ⟨op, bits, val, ho, hbi, hva, h1', h2', h3', hslot⟩
  have h1_0 : (Int64.ofInt (off1.toInt + 4 * i)).toInt = off1.toInt + 4 * i := int64_ofInt_toInt (by omega) (by omega)
  have h1_1 : (Int64.ofInt (off1.toInt + 4 * i + 1)).toInt = off1.toInt + 4 * i + 1 := int64_ofInt_toInt (by omega) (by omega)
  have h1_2 : (Int64.ofInt (off1.toInt + 4 * i + 2)).toInt = off1.toInt + 4 * i + 2 := int64_ofInt_toInt (by omega) (by omega)
  have h2_0 : (Int64.ofInt (off2.toInt + 4 * i)).toInt = off2.toInt + 4 * i := int64_ofInt_toInt (by omega) (by omega)
  have h2_1 : (Int64.ofInt (off2.toInt + 4 * i + 1)).toInt = off2.toInt + 4 * i + 1 := int64_ofInt_toInt (by omega) (by omega)
  have h2_2 : (Int64.ofInt (off2.toInt + 4 * i + 2)).toInt = off2.toInt + 4 * i + 2 := int64_ofInt_toInt (by omega) (by omega)
  refine ⟨op, bits, val, ?_, ?_, ?_, h1', h2', h3', hslot⟩
  · refine readVal_int_congr_bytes hb1 hb2
      (by rw [sizeofTy_int, inBounds_iff, h2_0]; dsimp only [IntKind.bytes, IntKind.bits]; omega)
      (by unfold Mem.isAligned; rw [alignofTy_int, h2_0]; dsimp only [IntKind.align, IntKind.bytes, IntKind.bits]; simp; omega)
      (fun j hj => by
        rw [sizeofTy_int] at hj; dsimp only [IntKind.bytes, IntKind.bits] at hj
        have h2j : (Int64.ofInt (off2.toInt + 4 * i)).toInt.toNat + j = off2.toInt.toNat + (4 * i + j) := by rw [h2_0]; omega
        have h1j : (Int64.ofInt (off1.toInt + 4 * i)).toInt.toNat + j = off1.toInt.toNat + (4 * i + j) := by rw [h1_0]; omega
        rw [h2j, h1j]
        exact hbytes (4 * i + j) (by omega)) ho
  · refine readVal_int_congr_bytes hb1 hb2
      (by rw [sizeofTy_int, inBounds_iff, h2_1]; dsimp only [IntKind.bytes, IntKind.bits]; omega)
      (by unfold Mem.isAligned; rw [alignofTy_int, h2_1]; dsimp only [IntKind.align, IntKind.bytes, IntKind.bits]; simp; omega)
      (fun j hj => by
        rw [sizeofTy_int] at hj; dsimp only [IntKind.bytes, IntKind.bits] at hj
        have h2j : (Int64.ofInt (off2.toInt + 4 * i + 1)).toInt.toNat + j = off2.toInt.toNat + (4 * i + 1 + j) := by rw [h2_1]; omega
        have h1j : (Int64.ofInt (off1.toInt + 4 * i + 1)).toInt.toNat + j = off1.toInt.toNat + (4 * i + 1 + j) := by rw [h1_1]; omega
        rw [h2j, h1j]
        exact hbytes (4 * i + 1 + j) (by omega)) hbi
  · refine readVal_int_congr_bytes hb1 hb2
      (by rw [sizeofTy_int, inBounds_iff, h2_2]; dsimp only [IntKind.bytes, IntKind.bits]; omega)
      (by unfold Mem.isAligned; rw [alignofTy_int, h2_2]; dsimp only [IntKind.align, IntKind.bytes, IntKind.bits]; simp; omega)
      (fun j hj => by
        rw [sizeofTy_int] at hj; dsimp only [IntKind.bytes, IntKind.bits] at hj
        have h2j : (Int64.ofInt (off2.toInt + 4 * i + 2)).toInt.toNat + j = off2.toInt.toNat + (4 * i + 2 + j) := by rw [h2_2]; omega
        have h1j : (Int64.ofInt (off1.toInt + 4 * i + 2)).toInt.toNat + j = off1.toInt.toNat + (4 * i + 2 + j) := by rw [h1_2]; omega
        rw [h2j, h1j]
        exact hbytes (4 * i + 2 + j) (by omega)) hva

theorem InflateStateInv.preserve_low_state_fields
    {tags : TypeEnv} {gEnv : Env} {m m' : Mem} {sb : BlockId} {soff : Int64}
    {iw iw' : InflateWitness}
    (hiw : InflateStateInv tags gEnv m (.ptr sb soff) iw)
    (hst_eq : iw'.stBid = iw.stBid)
    (hdisj' : ∀ wb, iw'.win? = some wb → wb ≠ iw'.stBid)
    (hsb_fields : ∀ fld ∈ ["state", "zalloc", "zfree", "opaque"],
      readField? tags m' (.ptr sb soff) "z_stream_s" fld =
        readField? tags m (.ptr sb soff) "z_stream_s" fld)
    (hroG : ∀ b blk, m.blocks b = some blk → blk.kind = .global → blk.perm = .ro → m'.blocks b = m.blocks b)
    (hbytes_hi : ∀ stblk stblk', m.blocks iw.stBid = some stblk → m'.blocks iw.stBid = some stblk' →
      BlockMetaEq stblk stblk' ∧ ∀ i, 168 ≤ i → i < stblk.size → stblk'.bytes i = stblk.bytes i)
    (hst_some' : ∃ stblk', m'.blocks iw.stBid = some stblk')
    (hmode_ok : ∃ mode', readNatField? tags m' (.ptr iw.stBid 0) "inflate_state" "mode" = some mode' ∧
      16180 ≤ mode' ∧ mode' ≤ 16211 ∧
      (mode' = 16180 ∨ mode' = 16197 ∨ mode' = 16198 ∨ (16199 ≤ mode' ∧ mode' ≤ 16205) →
        readNatField? tags m' (.ptr iw.stBid 0) "inflate_state" "mode" =
          readNatField? tags m (.ptr iw.stBid 0) "inflate_state" "mode"))
    (hlow_unch : ∀ fld, fld ∈ (["strm", "last", "wrap", "reqwrap", "flags", "dmax", "check", "total",
      "reqbits", "wbits", "length", "offset", "extra", "lenbits", "distbits", "ncode", "nlen", "ndist",
      "have", "sane", "back", "was", "next", "lencode", "distcode"] : List String) →
      readField? tags m' (.ptr iw.stBid 0) "inflate_state" fld =
        readField? tags m (.ptr iw.stBid 0) "inflate_state" fld)
    (hhd' : ∃ hd, readField? tags m' (.ptr iw.stBid 0) "inflate_state" "head" = some hd ∧
      (hd = .null ∨ ∃ hb hoff, hd = .ptr hb hoff))
    (hhavedict' : ∃ hd, readIntField? tags m' (.ptr iw.stBid 0) "inflate_state" "havedict" = some hd)
    (hhold_bits' : ∃ hold bits,
      readNatField? tags m' (.ptr iw.stBid 0) "inflate_state" "hold" = some hold ∧
      readNatField? tags m' (.ptr iw.stBid 0) "inflate_state" "bits" = some bits ∧ bits ≤ 39)
    (hwin_clause' : ∃ reqbits wbits wsize whave wnext wrap reqwrap mode,
      readNatField? tags m' (.ptr iw.stBid 0) "inflate_state" "reqbits" = some reqbits ∧
      readNatField? tags m' (.ptr iw.stBid 0) "inflate_state" "wbits" = some wbits ∧
      readNatField? tags m' (.ptr iw.stBid 0) "inflate_state" "wsize" = some wsize ∧
      readNatField? tags m' (.ptr iw.stBid 0) "inflate_state" "whave" = some whave ∧
      readNatField? tags m' (.ptr iw.stBid 0) "inflate_state" "wnext" = some wnext ∧
      readIntField? tags m' (.ptr iw.stBid 0) "inflate_state" "wrap" = some wrap ∧
      readIntField? tags m' (.ptr iw.stBid 0) "inflate_state" "reqwrap" = some reqwrap ∧
      readNatField? tags m' (.ptr iw.stBid 0) "inflate_state" "mode" = some mode ∧
      (reqbits = 0 ∨ (8 ≤ reqbits ∧ reqbits ≤ 15)) ∧
      (wbits = 0 ∨ (8 ≤ wbits ∧ wbits ≤ 15)) ∧
      (reqwrap = 0 → 8 ≤ reqbits) ∧
      (wrap = 0 → 8 ≤ wbits) ∧
      (16181 ≤ mode ∧ mode ≤ 16208 → 8 ≤ wbits) ∧
      match iw'.win? with
      | none => readField? tags m' (.ptr iw.stBid 0) "inflate_state" "window" = some .null ∧
          wsize = 0 ∧ whave = 0 ∧ wnext = 0
      | some wb => 8 ≤ wbits ∧ wbits ≤ 15 ∧
          readField? tags m' (.ptr iw.stBid 0) "inflate_state" "window" = some (.ptr wb 0) ∧
          ∃ wblk, m'.blocks wb = some wblk ∧ wblk.kind = .heap ∧ wblk.perm = .rw ∧
            2 ^ wbits ≤ wblk.size ∧ 1 ≤ wblk.align ∧
            ((wsize = 0 ∧ whave = 0 ∧ wnext = 0) ∨
             (wsize = 2 ^ wbits ∧ whave ≤ wsize ∧ wnext < wsize ∧
               (whave < wsize → wnext = whave) ∧
               ∀ j < whave, ∃ u : UInt8, wblk.bytes j = .byte u))) :
    InflateStateInv tags gEnv m' (.ptr sb soff) iw' := by
  have hhlz := hiw.headLastZero
  rcases hiw with ⟨hst_hrw, _, hs_st, hs_za, hs_zf, hs_op, hstrm, _, hlast, hwrap, hreqw,
    _, hflags, hdmax, hcheck, htotal, _, _, hrest, hnext, hlcdc, hmodes⟩
  rcases hst_hrw with ⟨stblk, hstb, hstk, hstp, hstsz, hstal⟩
  obtain ⟨stblk', hstb'⟩ := hst_some'
  obtain ⟨hmeta, hhi⟩ := hbytes_hi stblk stblk' hstb hstb'
  have hun : ∀ fld, fld ∈ (["strm", "last", "wrap", "reqwrap", "flags", "dmax", "check", "total",
      "reqbits", "wbits", "length", "offset", "extra", "lenbits", "distbits", "ncode", "nlen", "ndist",
      "have", "sane", "back", "was", "next", "lencode", "distcode"] : List String) →
      readNatField? tags m' (.ptr iw.stBid 0) "inflate_state" fld =
        readNatField? tags m (.ptr iw.stBid 0) "inflate_state" fld := by
    intro fld hm; unfold readNatField?; rw [hlow_unch fld hm]
  have hui : ∀ fld, fld ∈ (["strm", "last", "wrap", "reqwrap", "flags", "dmax", "check", "total",
      "reqbits", "wbits", "length", "offset", "extra", "lenbits", "distbits", "ncode", "nlen", "ndist",
      "have", "sane", "back", "was", "next", "lencode", "distcode"] : List String) →
      readIntField? tags m' (.ptr iw.stBid 0) "inflate_state" fld =
        readIntField? tags m (.ptr iw.stBid 0) "inflate_state" fld := by
    intro fld hm; unfold readIntField?; rw [hlow_unch fld hm]
  have hst_hrw' : HeapRwBlock m' iw.stBid 8328 8 :=
    ⟨stblk', hstb', hmeta.2.2.2.1.trans hstk, hmeta.2.2.1.trans hstp, hmeta.1 ▸ hstsz, hmeta.2.1 ▸ hstal⟩
  rcases hmode_ok with ⟨mode', hmode_rf', hmlo', hmhi', hmode_same⟩
  rcases hhold_bits' with ⟨hold', bits', hhold', hbits', hbits_le'⟩
  rcases hrest with ⟨_, _, le, off, ex, lb, db, nc, nl, nd, hv, sn, bk, was,
    _, _, _, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, hsn1, r11, hbk1, hbk2, r12⟩
  refine ⟨hst_eq ▸ hst_hrw', hdisj',
    (hsb_fields "state" (by simp)).trans (hst_eq ▸ hs_st),
    (hsb_fields "zalloc" (by simp)).trans hs_za,
    (hsb_fields "zfree" (by simp)).trans hs_zf,
    by simpa [hsb_fields "opaque" (by simp)] using hs_op,
    hst_eq ▸ (hlow_unch "strm" (by decide)).trans hstrm,
    ⟨mode', hst_eq ▸ hmode_rf', hmlo', hmhi', fun h16 => hst_eq ▸ ((hui "last" (by decide)).trans
      (hhlz ((hmode_same (Or.inl h16)).symm.trans (by rw [← h16]; exact hmode_rf'))))⟩,
    by simpa [hst_eq, hui "last" (by decide)] using hlast,
    by simpa [hst_eq, hui "wrap" (by decide)] using hwrap,
    by simpa [hst_eq, hui "reqwrap" (by decide)] using hreqw,
    hst_eq ▸ hhavedict',
    by simpa [hst_eq, hui "flags" (by decide)] using hflags,
    by simpa [hst_eq, hun "dmax" (by decide)] using hdmax,
    by simpa [hst_eq, hun "check" (by decide)] using hcheck,
    by simpa [hst_eq, hun "total" (by decide)] using htotal,
    hst_eq ▸ hhd',
    hst_eq ▸ hwin_clause',
    ⟨hold', bits', le, off, ex, lb, db, nc, nl, nd, hv, sn, bk, was,
      hst_eq ▸ hhold', hst_eq ▸ hbits', hbits_le',
      hst_eq ▸ (hun "length" (by decide)).trans r1,
      hst_eq ▸ (hun "offset" (by decide)).trans r2,
      hst_eq ▸ (hun "extra" (by decide)).trans r3,
      hst_eq ▸ (hun "lenbits" (by decide)).trans r4,
      hst_eq ▸ (hun "distbits" (by decide)).trans r5,
      hst_eq ▸ (hun "ncode" (by decide)).trans r6,
      hst_eq ▸ (hun "nlen" (by decide)).trans r7,
      hst_eq ▸ (hun "ndist" (by decide)).trans r8,
      hst_eq ▸ (hun "have" (by decide)).trans r9,
      hst_eq ▸ (hui "sane" (by decide)).trans r10, hsn1,
      hst_eq ▸ (hui "back" (by decide)).trans r11, hbk1, hbk2,
      hst_eq ▸ (hun "was" (by decide)).trans r12⟩,
    by simpa [hst_eq, hlow_unch "next" (by decide)] using hnext,
    ?_, ?_⟩
  · rcases hlcdc with ⟨lc, dc, hlc, hdc, hdisj⟩
    refine ⟨lc, dc, hst_eq ▸ (hlow_unch "lencode" (by decide)).trans hlc,
      hst_eq ▸ (hlow_unch "distcode" (by decide)).trans hdc, hdisj.imp
        (fun h => hst_eq ▸ h)
        (fun ⟨blf, blklf, bdf, blkdf, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ =>
          ⟨blf, blklf, bdf, blkdf, h1, (hroG blf blklf h2 h3 h4).trans h2, h3, h4, h5,
            h6, (hroG bdf blkdf h7 h8 h9).trans h7, h8, h9, h10⟩)⟩
  · intro m_cur hm_cur
    rw [hst_eq] at hm_cur
    have hct_same : ∀ p root count isDist, CodeTableValid tags m p root count isDist →
        (p = .ptr iw.stBid 1384 ∨ (∃ doff, p = .ptr iw.stBid (Int64.ofNat (1384 + 4 * doff)) ∧ doff ≤ 1732) ∨
         (∃ bg blkg, p = .ptr bg 0 ∧ m.blocks bg = some blkg ∧ blkg.kind = .global ∧ blkg.perm = .ro)) →
        CodeTableValid tags m' p root count isDist := by
      intro p root count isDist hct hp_or
      rcases hp_or with rfl | ⟨doff, rfl, hdoff⟩ | ⟨bg, blkg, rfl, hbg, hgk, hgp⟩
      · rcases hct with ⟨hr1, hr2, hc1, hc2, b1', off1', blk1', hpeq, hb1', hin, hal, hslots⟩
        injection hpeq with h1 h2; subst h1 h2
        rw [hstb] at hb1'; injection hb1' with hb_eq; subst hb_eq
        refine codeTableValid_transfer ⟨hr1, hr2, hc1, hc2, iw.stBid, 1384, stblk, rfl, hstb, hin, hal, hslots⟩ hstb hstb'
          (by simpa [Mem.inBounds, hmeta.1] using hin)
          (by simpa [Mem.isAligned, hmeta.2.2.2.2] using hal)
          (fun j hj => by
            have hsz_in := (inBounds_iff.mp hin).2
            have h1384 : (1384 : Int64).toInt.toNat = 1384 := by decide
            rw [h1384] at hsz_in ⊢
            exact hhi (1384 + j) (by omega) (by omega))
      · rcases hct with ⟨hr1, hr2, hc1, hc2, b1', off1', blk1', hpeq, hb1', hin, hal, hslots⟩
        injection hpeq with h1 h2; subst h1 h2
        rw [hstb] at hb1'; injection hb1' with hb_eq; subst hb_eq
        have hlim := stblk.sizeLt; rw [ptrDiffLimit_val] at hlim
        have hoff_eq : (Int64.ofNat (1384 + 4 * doff)).toInt.toNat = 1384 + 4 * doff := by
          change (Int64.ofInt ((1384 + 4 * doff : Nat) : Int)).toInt.toNat = _
          rw [int64_ofInt_toInt (by omega) (by omega)]; omega
        have hsz_in := (inBounds_iff.mp hin).2
        refine codeTableValid_transfer ⟨hr1, hr2, hc1, hc2, iw.stBid, Int64.ofNat (1384 + 4 * doff), stblk, rfl, hstb, hin, hal, hslots⟩ hstb hstb'
          (by simpa [Mem.inBounds, hmeta.1] using hin)
          (by simpa [Mem.isAligned, hmeta.2.2.2.2] using hal)
          (fun j hj => by
            rw [hoff_eq] at hsz_in ⊢
            exact hhi (1384 + 4 * doff + j) (by omega) (by omega))
      · exact CodeTableValid.congr_block rfl (hroG bg blkg hbg hgk hgp) hct
    have hlens_same : ∀ (offN : Nat) (v : BitVec 16), 168 ≤ offN → offN + 2 ≤ 8328 →
        Sem.readVal tags m iw.stBid (Int64.ofNat offN) (.int .u16) = some (.int .u16 v) →
        Sem.readVal tags m' iw.stBid (Int64.ofNat offN) (.int .u16) = some (.int .u16 v) := by
      intro offN v hlo hhi_n hrd
      have hlim := stblk.sizeLt; rw [ptrDiffLimit_val] at hlim
      have hoff_eq : (Int64.ofNat offN).toInt = (offN : Int) := by
        change (Int64.ofInt (offN : Int)).toInt = _; exact int64_ofInt_toInt (by omega) (by omega)
      have hrb : Mem.isAligned stblk (Int64.ofNat offN) (alignofTy tags (.int .u16)) = true := by
        unfold Sem.readVal at hrd; simp only [CTy.unqual, CTy.intKind?, hstb, bind, Option.bind, guard] at hrd
        rw [alignofTy_int]
        cases ha : Mem.isAligned stblk (Int64.ofNat offN) IntKind.u16.align
        · simp [ha] at hrd
        · rfl
      refine readVal_int_congr_bytes hstb hstb'
        (by rw [sizeofTy_int, inBounds_iff, hoff_eq, hmeta.1]; dsimp only [IntKind.bytes, IntKind.bits]; omega)
        (by simpa [Mem.isAligned, hmeta.2.2.2.2] using hrb)
        (fun j hj => by
          rw [sizeofTy_int] at hj; dsimp only [IntKind.bytes, IntKind.bits] at hj
          have hn : (Int64.ofNat offN).toInt.toNat = offN := by rw [hoff_eq]; omega
          rw [hn]; exact hhi (offN + j) (by omega) (by omega)) hrd
    have hmc_eq : m_cur = mode' := by rw [hm_cur] at hmode_rf'; exact Option.some.inj hmode_rf'
    subst m_cur
    refine ⟨fun hm97 => ?_, fun hm98 => ?_, fun hm99 => ?_⟩
    · have hm_old := (hmode_same (Or.inr (Or.inl hm97))).symm.trans hm_cur
      obtain ⟨nc0, nl0, nd0, hv0, hnc, hnl, hnd, hhv, b1, b2, b3, b4, b5, b6, hord⟩ := (hmodes mode' hm_old).1 hm97
      refine ⟨nc0, nl0, nd0, hv0, hst_eq ▸ (hun "ncode" (by decide)).trans hnc,
        hst_eq ▸ (hun "nlen" (by decide)).trans hnl, hst_eq ▸ (hun "ndist" (by decide)).trans hnd,
        hst_eq ▸ (hun "have" (by decide)).trans hhv, b1, b2, b3, b4, b5, b6, fun j hj => ?_⟩
      obtain ⟨v, hrv, hvle⟩ := hord j hj
      have hidx_all : ∀ k < 19, inflateOrder[k]?.getD 0 ≤ 18 := by decide
      have hidx_le : inflateOrder[j]?.getD 0 ≤ 18 := hidx_all j (by omega)
      exact ⟨v, hst_eq ▸ hlens_same _ v (by omega) (by omega) hrv, hvle⟩
    · have hm_old := (hmode_same (Or.inr (Or.inr (Or.inl hm98)))).symm.trans hm_cur
      obtain ⟨nl0, nd0, hv0, lb0, cnt0, hnl, hnd, hhv, hlb, b1, b2, b3, b4, b5, b6, hct, hcle, hdc98, hlen⟩ :=
        (hmodes mode' hm_old).2.1 hm98
      refine ⟨nl0, nd0, hv0, lb0, cnt0, hst_eq ▸ (hun "nlen" (by decide)).trans hnl,
        hst_eq ▸ (hun "ndist" (by decide)).trans hnd, hst_eq ▸ (hun "have" (by decide)).trans hhv,
        hst_eq ▸ (hun "lenbits" (by decide)).trans hlb, b1, b2, b3, b4, b5, b6,
        hst_eq ▸ hct_same _ lb0 cnt0 false hct (Or.inl rfl), hcle,
        hst_eq ▸ (hlow_unch "distcode" (by decide)).trans hdc98, fun i hi => ?_⟩
      obtain ⟨v, hrv, hvle⟩ := hlen i hi
      exact ⟨v, hst_eq ▸ hlens_same _ v (by omega) (by omega) hrv, hvle⟩
    · have hm_old := (hmode_same (Or.inr (Or.inr (Or.inr hm99)))).symm.trans hm_cur
      obtain ⟨lc0, dc0, lb0, db0, le0, off0, ex0, was0, back0,
        hlc, hdc, hlb, hdb, hle, hoff, hex, hwas, hback,
        blb, bdb, ⟨lcnt, hctl, hcl_le⟩, ⟨dcnt, hctd, hdlay⟩, m1, m2, m3, m4⟩ := (hmodes mode' hm_old).2.2 hm99
      rcases hlcdc with ⟨lc1, dc1, hlc1, hdc1, hdisj⟩
      rw [hlc] at hlc1; injection hlc1 with hlc_eq; subst hlc_eq
      rw [hdc] at hdc1; injection hdc1 with hdc_eq; subst hdc_eq
      have hctl' : CodeTableValid tags m' lc0 lb0 lcnt false := by
        rcases hdisj with ⟨rfl, _⟩ | ⟨blf, blklf, _, _, _, h2, h3, h4, rfl, _⟩
        · exact hct_same _ lb0 lcnt false hctl (Or.inl rfl)
        · exact hct_same _ lb0 lcnt false hctl (Or.inr (Or.inr ⟨blf, blklf, rfl, h2, h3, h4⟩))
      have hctd' : CodeTableValid tags m' dc0 db0 dcnt true := by
        rcases hdisj with ⟨_, doff, rfl, hdoff⟩ | ⟨_, _, bdf, blkdf, _, _, _, _, _, _, h7, h8, h9, rfl⟩
        · exact hct_same _ db0 dcnt true hctd (Or.inr (Or.inl ⟨doff, rfl, hdoff⟩))
        · exact hct_same _ db0 dcnt true hctd (Or.inr (Or.inr ⟨bdf, blkdf, rfl, h7, h8, h9⟩))
      exact ⟨lc0, dc0, lb0, db0, le0, off0, ex0, was0, back0,
        hst_eq ▸ (hlow_unch "lencode" (by decide)).trans hlc,
        hst_eq ▸ (hlow_unch "distcode" (by decide)).trans hdc,
        hst_eq ▸ (hun "lenbits" (by decide)).trans hlb,
        hst_eq ▸ (hun "distbits" (by decide)).trans hdb,
        hst_eq ▸ (hun "length" (by decide)).trans hle,
        hst_eq ▸ (hun "offset" (by decide)).trans hoff,
        hst_eq ▸ (hun "extra" (by decide)).trans hex,
        hst_eq ▸ (hun "was" (by decide)).trans hwas,
        hst_eq ▸ (hui "back" (by decide)).trans hback,
        blb, bdb, ⟨lcnt, hctl', hst_eq ▸ hcl_le⟩, ⟨dcnt, hctd', by rw [hst_eq]; exact hdlay⟩, m1, m2, m3, m4⟩

theorem InflateStateInv.preserve_low_state_only
    {tags : TypeEnv} {gEnv : Env} {m m' : Mem} {sb : BlockId} {soff : Int64}
    {iw iw' : InflateWitness}
    (hiw : InflateStateInv tags gEnv m (.ptr sb soff) iw)
    (hst_eq : iw'.stBid = iw.stBid)
    (hdisj' : ∀ wb, iw'.win? = some wb → wb ≠ iw'.stBid)
    (hsb_eq : m'.blocks sb = m.blocks sb)
    (hroG : ∀ b blk, m.blocks b = some blk → blk.kind = .global → blk.perm = .ro → m'.blocks b = m.blocks b)
    (hbytes_hi : ∀ stblk stblk', m.blocks iw.stBid = some stblk → m'.blocks iw.stBid = some stblk' →
      BlockMetaEq stblk stblk' ∧ ∀ i, 168 ≤ i → i < stblk.size → stblk'.bytes i = stblk.bytes i)
    (hst_some' : ∃ stblk', m'.blocks iw.stBid = some stblk')
    (hmode_ok : ∃ mode', readNatField? tags m' (.ptr iw.stBid 0) "inflate_state" "mode" = some mode' ∧
      16180 ≤ mode' ∧ mode' ≤ 16211 ∧
      (mode' = 16180 ∨ mode' = 16197 ∨ mode' = 16198 ∨ (16199 ≤ mode' ∧ mode' ≤ 16205) →
        readNatField? tags m' (.ptr iw.stBid 0) "inflate_state" "mode" =
          readNatField? tags m (.ptr iw.stBid 0) "inflate_state" "mode"))
    (hlow_unch : ∀ fld, fld ∈ (["strm", "last", "wrap", "reqwrap", "flags", "dmax", "check", "total",
      "reqbits", "wbits", "length", "offset", "extra", "lenbits", "distbits", "ncode", "nlen", "ndist",
      "have", "sane", "back", "was", "next", "lencode", "distcode"] : List String) →
      readField? tags m' (.ptr iw.stBid 0) "inflate_state" fld =
        readField? tags m (.ptr iw.stBid 0) "inflate_state" fld)
    (hhd' : ∃ hd, readField? tags m' (.ptr iw.stBid 0) "inflate_state" "head" = some hd ∧
      (hd = .null ∨ ∃ hb hoff, hd = .ptr hb hoff))
    (hhavedict' : ∃ hd, readIntField? tags m' (.ptr iw.stBid 0) "inflate_state" "havedict" = some hd)
    (hhold_bits' : ∃ hold bits,
      readNatField? tags m' (.ptr iw.stBid 0) "inflate_state" "hold" = some hold ∧
      readNatField? tags m' (.ptr iw.stBid 0) "inflate_state" "bits" = some bits ∧ bits ≤ 39)
    (hwin_clause' : ∃ reqbits wbits wsize whave wnext wrap reqwrap mode,
      readNatField? tags m' (.ptr iw.stBid 0) "inflate_state" "reqbits" = some reqbits ∧
      readNatField? tags m' (.ptr iw.stBid 0) "inflate_state" "wbits" = some wbits ∧
      readNatField? tags m' (.ptr iw.stBid 0) "inflate_state" "wsize" = some wsize ∧
      readNatField? tags m' (.ptr iw.stBid 0) "inflate_state" "whave" = some whave ∧
      readNatField? tags m' (.ptr iw.stBid 0) "inflate_state" "wnext" = some wnext ∧
      readIntField? tags m' (.ptr iw.stBid 0) "inflate_state" "wrap" = some wrap ∧
      readIntField? tags m' (.ptr iw.stBid 0) "inflate_state" "reqwrap" = some reqwrap ∧
      readNatField? tags m' (.ptr iw.stBid 0) "inflate_state" "mode" = some mode ∧
      (reqbits = 0 ∨ (8 ≤ reqbits ∧ reqbits ≤ 15)) ∧
      (wbits = 0 ∨ (8 ≤ wbits ∧ wbits ≤ 15)) ∧
      (reqwrap = 0 → 8 ≤ reqbits) ∧
      (wrap = 0 → 8 ≤ wbits) ∧
      (16181 ≤ mode ∧ mode ≤ 16208 → 8 ≤ wbits) ∧
      match iw'.win? with
      | none => readField? tags m' (.ptr iw.stBid 0) "inflate_state" "window" = some .null ∧
          wsize = 0 ∧ whave = 0 ∧ wnext = 0
      | some wb => 8 ≤ wbits ∧ wbits ≤ 15 ∧
          readField? tags m' (.ptr iw.stBid 0) "inflate_state" "window" = some (.ptr wb 0) ∧
          ∃ wblk, m'.blocks wb = some wblk ∧ wblk.kind = .heap ∧ wblk.perm = .rw ∧
            2 ^ wbits ≤ wblk.size ∧ 1 ≤ wblk.align ∧
            ((wsize = 0 ∧ whave = 0 ∧ wnext = 0) ∨
             (wsize = 2 ^ wbits ∧ whave ≤ wsize ∧ wnext < wsize ∧
               (whave < wsize → wnext = whave) ∧
               ∀ j < whave, ∃ u : UInt8, wblk.bytes j = .byte u))) :
    InflateStateInv tags gEnv m' (.ptr sb soff) iw' := by
  exact InflateStateInv.preserve_low_state_fields hiw hst_eq hdisj'
    (fun _ _ => readField?_congr_block tags hsb_eq) hroG hbytes_hi hst_some'
    hmode_ok hlow_unch hhd' hhavedict' hhold_bits' hwin_clause'

local macro "vc_decl_state" : tactic => `(tactic| (
  rw [vcStmt_eq_vcStmtGen, vcStmtGen_block_cons_mk, vcStmtListGen_cons_mk]
  simp only [List.contains_nil, Bool.false_eq_true, ↓reduceIte]
  rw [vcStmtGen_decl_mk, vcDeclList_reg_none_mk, vcDeclList_nil_mk]
  simp only [sizeofTy_ptr, alignofTy_ptr, ptrDiffLimit_val]
  refine ⟨by decide, by decide, rfl, ?_⟩))

/-! ## 2. `inflateGetDictionary` (`ContractSafe`) -/

def InflateGetDictPre (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (m : Mem) (os : OSState) (args : List Val) : Prop :=
  LibGlobalsOk prog gEnv m0 os0 m os ∧
  ∃ strmPtr dictPtr dlenPtr, args = [strmPtr, dictPtr, dlenPtr] ∧
    (strmPtr = .null ∨
     ∃ sb soff iw whave, strmPtr = .ptr sb soff ∧
       InflateStateInv prog.tags gEnv m strmPtr iw ∧
       sb ∉ iw.ownedList ∧ HeapBlocksFreshFromLib m0 os0 iw.ownedList ∧
       readNatField? prog.tags m (.ptr iw.stBid 0) "inflate_state" "whave" = some whave ∧
       (dictPtr = .null ∨ (Writable m dictPtr (min whave 32768) ∧
         DisjointFrom dictPtr (fun b => b ∈ iw.ownedList) ∧
         SeparatedSlices dictPtr (min whave 32768) strmPtr
           (sizeofTy prog.tags (.structTy "z_stream_s")))) ∧
       (dlenPtr = .null ∨ (TypedCell prog.tags m dlenPtr (.int .u32) ∧
         DisjointFrom dlenPtr (fun b => b ∈ iw.ownedList) ∧
         SeparatedSlices dlenPtr (sizeofTy prog.tags (.int .u32)) strmPtr
           (sizeofTy prog.tags (.structTy "z_stream_s")))))

def InflateGetDictPost (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (m : Mem) (os : OSState) (args : List Val) (ret : Val) (m' : Mem) (os' : OSState) : Prop :=
  os' = os ∧ LibGlobalsOk prog gEnv m0 os0 m' os' ∧
  ∃ strmPtr dictPtr dlenPtr r, args = [strmPtr, dictPtr, dlenPtr] ∧ ret = .int .i32 r ∧
    (MemBlocksUnchanged m m' ∨
     ∃ sb soff iw mr, strmPtr = .ptr sb soff ∧
       InflateStateInv prog.tags gEnv m strmPtr iw ∧
       LocalEffect m m' os os mr (fun _ => False) (fun _ => False) (fun _ => False) ∧
       (∀ rg ∈ mr, (∃ db doff, dictPtr = .ptr db doff ∧
           0 < (readNatField? prog.tags m (.ptr iw.stBid 0) "inflate_state" "whave").getD 32768 ∧
           rg = (db, doff.toInt.toNat,
             doff.toInt.toNat + (readNatField? prog.tags m (.ptr iw.stBid 0) "inflate_state" "whave").getD 32768)) ∨
         (∃ lb loff, dlenPtr = .ptr lb loff ∧
           rg = (lb, loff.toInt.toNat, loff.toInt.toNat + 4))))

private def inflateGetDictAnn : AnnStmt :=
  annotateCStmt {} inflateTU_fn_inflateGetDictionary.body

private theorem inflateGetDictAnn_erase :
    inflateGetDictAnn.erase = inflateTU_fn_inflateGetDictionary.body :=
  erase_annotateCStmt {} inflateTU_fn_inflateGetDictionary.body

private noncomputable def inflateGetDictSpecs {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) :
    SpecEnv prog zlibPointerConfig (zlibExt userExt) :=
  Zlib.Proof.SpecEnv.insert
    (Zlib.Proof.SpecEnv.insert (SpecEnv.empty prog zlibPointerConfig (zlibExt userExt))
      (inflateStateCheckSpec h userExt).spec)
    (memcpySpec h.prog_fns_memcpy (zlibExt_memcpy_iff userExt))

theorem readField?_u32_of_readNatField?_schema {tags : TypeEnv} {m : Mem} {b : BlockId} {off : Int64}
    {schema : StructSchema} {stTag fld : String} {fd : FieldDesc} {n : Nat}
    (hok : StructLayoutOK tags schema)
    (hty : schema.ty = .structTy stTag)
    (hf : schema.field? fld = some fd)
    (hfty : fd.ty.unqual = .int .u32)
    (hrn : readNatField? tags m (.ptr b off) stTag fld = some n) :
    n < 2 ^ 32 ∧
      readField? tags m (.ptr b off) stTag fld =
        some (.int .u32 (BitVec.ofNat IntKind.u32.bits n)) := by
  obtain ⟨hlt, hrv⟩ := readVal_u32_of_readNatField?_schema hok hty hf hfty hrn
  refine ⟨hlt, ?_⟩
  have hfl := hok.fieldLayoutSome fd (StructSchema.field?_mem hf).1
  rw [(StructSchema.field?_mem hf).2] at hfl
  unfold readField?
  rw [← hty, hfl]
  simpa [bind, Option.bind] using hrv

theorem readVal_u64_of_readNatField?_schema {tags : TypeEnv} {m : Mem} {b : BlockId} {off : Int64}
    {schema : StructSchema} {stTag fld : String} {fd : FieldDesc} {n : Nat}
    (hok : StructLayoutOK tags schema)
    (hty : schema.ty = .structTy stTag)
    (hf : schema.field? fld = some fd)
    (hfty : fd.ty.unqual = .int .u64)
    (hrn : readNatField? tags m (.ptr b off) stTag fld = some n) :
    n < 2 ^ 64 ∧
      Sem.readVal tags m b (Int64.ofInt (off.toInt + fd.off)) fd.ty =
        some (.int .u64 (BitVec.ofNat IntKind.u64.bits n)) := by
  unfold readNatField? at hrn
  cases hrf : readField? tags m (.ptr b off) stTag fld with
  | none => simp [hrf] at hrn
  | some val =>
    have hrd := readVal_of_readField?_schema hok hty hf hrf
    have hinv : ∃ bv, val = .int .u64 bv := by
      unfold Sem.readVal at hrd; rw [hfty] at hrd
      dsimp only [CTy.unqual, CTy.intKind?, bind, Option.bind, guard, pure, Pure.pure,
        failure, Alternative.failure] at hrd
      cases hm : m.blocks b with
      | none => rw [hm] at hrd; cases hrd
      | some blk =>
        rw [hm] at hrd; dsimp only at hrd
        by_cases ha : Mem.isAligned blk (Int64.ofInt (off.toInt + fd.off)) IntKind.u64.align = true
        · rw [ite_eq_left_iff.mpr (fun h => absurd ha h)] at hrd; dsimp only at hrd
          cases hrb : m.readBytes b (Int64.ofInt (off.toInt + fd.off)) IntKind.u64.bytes with
          | none => rw [hrb] at hrd; cases hrd
          | some bs =>
            rw [hrb] at hrd; dsimp only at hrd
            cases hdec : Mem.decodeInt .u64 bs with
            | none => rw [hdec] at hrd; cases hrd
            | some bv => rw [hdec] at hrd; dsimp only at hrd; injection hrd with hval; exact ⟨bv, hval.symm⟩
        · rw [ite_eq_right_iff.mpr (fun h => absurd h ha)] at hrd; cases hrd
    obtain ⟨bv, rfl⟩ := hinv
    simp only [hrf, bind, Option.bind, IntKind.signed, Bool.not_false, ↓reduceIte,
      Option.some.injEq] at hrn
    subst hrn
    have hbv : BitVec.ofNat IntKind.u64.bits bv.toNat = bv :=
      (BitVec.ofNat_toNat _ bv).trans (BitVec.setWidth_eq bv)
    exact ⟨by simpa [IntKind.bits] using bv.isLt, by rwa [hbv]⟩

theorem readField?_u64_of_readNatField?_schema {tags : TypeEnv} {m : Mem} {b : BlockId} {off : Int64}
    {schema : StructSchema} {stTag fld : String} {fd : FieldDesc} {n : Nat}
    (hok : StructLayoutOK tags schema)
    (hty : schema.ty = .structTy stTag)
    (hf : schema.field? fld = some fd)
    (hfty : fd.ty.unqual = .int .u64)
    (hrn : readNatField? tags m (.ptr b off) stTag fld = some n) :
    n < 2 ^ 64 ∧
      readField? tags m (.ptr b off) stTag fld =
        some (.int .u64 (BitVec.ofNat IntKind.u64.bits n)) := by
  obtain ⟨hlt, hrv⟩ := readVal_u64_of_readNatField?_schema hok hty hf hfty hrn
  refine ⟨hlt, ?_⟩
  have hfl := hok.fieldLayoutSome fd (StructSchema.field?_mem hf).1
  rw [(StructSchema.field?_mem hf).2] at hfl
  unfold readField?
  rw [← hty, hfl]
  simpa [bind, Option.bind] using hrv

set_option maxHeartbeats 400000 in
theorem inflateGetDict_vcFn {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) :
    vcFn prog zlibPointerConfig (inflateGetDictSpecs h userExt)
      inflateTU_fn_inflateGetDictionary inflateGetDictAnn
      (InflateGetDictPre prog gEnv m0 os0) (InflateGetDictPost prog gEnv m0 os0) := by
  let fchk := inflateStateCheckSpec h userExt
  let fmcp : CallSpec prog zlibPointerConfig (zlibExt userExt) :=
    memcpySpec h.prog_fns_memcpy (zlibExt_memcpy_iff userExt)
  have hsym_chk : fchk.spec.sym = "inflateStateCheck" := fchk.sym_eq
  have hsym_mcp : fmcp.sym = "memcpy" := rfl
  have hctr_mcp : (inflateGetDictSpecs h userExt).toContracts "memcpy" = some fmcp.toCallContract := by
    dsimp only [inflateGetDictSpecs]; rw [SpecEnv.toContracts_apply, ← hsym_mcp, Zlib.Proof.SpecEnv.insert_self]; rfl
  have hctr_chk : (inflateGetDictSpecs h userExt).toContracts "inflateStateCheck" =
      some fchk.spec.toCallContract := by
    dsimp only [inflateGetDictSpecs]
    rw [SpecEnv.toContracts_apply, Zlib.Proof.SpecEnv.insert_ne _ _ (by rw [hsym_mcp]; decide),
      ← hsym_chk, Zlib.Proof.SpecEnv.insert_self]; rfl
  rw [vcFn_nonVoid rfl rfl rfl]
  rintro m os _ _ _ ⟨hlib, strmPtr, dictPtr, dlenPtr, rfl, hst_or⟩
  dsimp only [inflateTU_fn_inflateGetDictionary, inflateGetDictAnn, annotateCStmt, annotateCStmtAux,
    annotateCStmtListAux, fnEntryState, fnEntryPost,
    List.zip, List.zipWith, List.reverse, List.reverseAux, List.map]
  vc_zlib_env h
  vc_decl_state
  rw [vcStmtListGen_cons_mk, vcStmtGen_ifStmt_none_mk, vcExprR_call_mk]
  refine vcExprR_var_fnProto h.base rfl rfl (by decide) (by decide) h.prog_fnProtos_inflateStateCheck ?_
  dsimp only [CTy.unqual]; rw [hctr_chk]; dsimp only [CallSpec.toCallContract]
  refine ⟨fchk.sym_eq.symm, fchk.retTy_eq.symm, by rw [fchk.paramTys_eq], fchk.variadic_eq.symm, ?_⟩
  vc_steps
  rcases hst_or with rfl | ⟨sb, soff, iw, whave0, rfl, hiw, hsb_not_own, hfresh, hwh0_f, hdict_or, hdlen_or⟩
  · have hco : Sem.coerceCallArgs m fchk.spec.paramTys fchk.spec.variadic
        [(.null, .ptr (.typedef "z_stream" (.structTy "z_stream_s")))] = some [.null] := by
      rw [fchk.paramTys_eq, fchk.variadic_eq]; exact coerceCallArgs_singleton_scalar (Or.inl rfl)
    rw [hco]; dsimp only; rw [fchk.pre_eq]
    refine ⟨by decide, ⟨hlib, .null, rfl, Or.inl rfl⟩, ?_⟩
    intro rv_chk m_chk os_chk hpo_chk
    rw [fchk.post_eq] at hpo_chk
    rcases hpo_chk with ⟨hmu, rfl, hlib', _, hargs', hdisj⟩
    injection hargs' with hp'; subst hp'
    have hrv1 : rv_chk = .int .i32 1 := by
      rcases hdisj with ⟨_, hr⟩ | ⟨⟨_, hbad⟩, _⟩
      · exact hr
      · simp [InflateStateInv, readField?] at hbad
    subst hrv1
    exact ⟨fun _ => ⟨⟨by decide, by decide⟩, rfl, hlib', .null, dictPtr, dlenPtr, _, rfl, rfl, Or.inl hmu⟩,
      fun hc => False.elim (hc (by decide))⟩
  · have hco : Sem.coerceCallArgs m fchk.spec.paramTys fchk.spec.variadic
        [(.ptr sb soff, .ptr (.typedef "z_stream" (.structTy "z_stream_s")))] = some [.ptr sb soff] := by
      rw [fchk.paramTys_eq, fchk.variadic_eq]; exact coerceCallArgs_singleton_scalar (Or.inr ⟨sb, soff, rfl⟩)
    rw [hco]; dsimp only; rw [fchk.pre_eq]
    refine ⟨(fun hbad => by cases hbad), ⟨hlib, .ptr sb soff, rfl, Or.inr ⟨iw, hiw⟩⟩, ?_⟩
    intro rv_chk m_chk os_chk hpo_chk
    rw [fchk.post_eq] at hpo_chk
    rcases hpo_chk with ⟨hmu, hos_chk, hlib', _, hargs', hdisj⟩
    subst os_chk
    injection hargs' with hp'; subst hp'
    have hrv0 : rv_chk = .int .i32 0 := by
      rcases hdisj with ⟨hbad, _⟩ | ⟨_, hr⟩
      · cases hbad
      · exact hr
    subst hrv0
    refine ⟨fun hc => False.elim (hc rfl), fun _ => ?_⟩
    have hok_s := zStreamLayoutOK_of_init h
    have hok_i := inflateStateLayoutOK_of_init h
    -- `state = (struct inflate_state FAR *)strm->state;`
    vc_step
    refine vcExprR_arrow_readField?_schema hok_s rfl (by decide) (by decide) rfl rfl rfl
      (by zlib_schema_field_tac) (by decide)
      ((readField?_congr_block prog.tags (hmu.2 sb)).trans hiw.2.2.1) ?_
    dsimp only [vcCast, Sem.castVal, CTy.isVoid, CTy.unqual, CTy.intKind?,
      vcDiscardAssignStepCont, RegEnv.lookup, RegEnv.set, beq_self_eq_true, ↓reduceIte,
      Sem.assignOpToBin?, vcBindVal]
    refine ⟨by decide, rfl, Or.inr ⟨iw.stBid, 0, rfl⟩, ?_⟩
    rintro _ rfl
    rcases hiw.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 with
      ⟨_, wbits0, wsize0, whave_i, wnext0, _, _, _, _, hwbits0, hwsize0, hwhave_i, hwnext0,
       _, _, _, _, _, _, _, _, hwin_match⟩
    have hwh_eq : whave_i = whave0 := Option.some.inj (hwhave_i.symm.trans hwh0_f); subst whave_i
    obtain ⟨hwh_lt32, hwh_rf⟩ := readField?_u32_of_readNatField?_schema hok_i rfl (by zlib_schema_field_tac) rfl hwh0_f
    obtain ⟨hwn_lt32, hwn_rf⟩ := readField?_u32_of_readNatField?_schema hok_i rfl (by zlib_schema_field_tac) rfl hwnext0
    let regs_gd : List (String × Val × CTy) :=
      [("state", .ptr iw.stBid 0, .ptr (.structTy "inflate_state")),
       ("dictLength", dlenPtr, .ptr (.typedef "uInt" (.int .u32))),
       ("dictionary", dictPtr, .ptr (.typedef "Bytef" (.typedef "Byte" (.int .u8)))),
       ("strm", .ptr sb soff, .typedef "z_streamp" (.ptr (.typedef "z_stream" (.structTy "z_stream_s"))))]
    let mrDict : List (BlockId × Nat × Nat) :=
      if whave0 = 0 then [] else match dictPtr with
      | .ptr db doff => [(db, doff.toInt.toNat, doff.toInt.toNat + whave0)]
      | _ => []
    have hmrDict_ok : ∀ rg ∈ mrDict, ∃ db doff, dictPtr = .ptr db doff ∧ rg.1 = db := by
      by_cases hwhz : whave0 = 0
      · intro rg hrg; simp [mrDict, hwhz] at hrg
      · cases dictPtr with
        | ptr db doff => intro rg hrg; simp [mrDict, hwhz] at hrg; subst hrg; exact ⟨db, doff, rfl, rfl⟩
        | _ => intro rg hrg; simp [mrDict] at hrg
    have hmrDict_range : ∀ rg ∈ mrDict, ∃ db doff, dictPtr = .ptr db doff ∧ 0 < whave0 ∧
        rg = (db, doff.toInt.toNat, doff.toInt.toNat + whave0) := by
      by_cases hwhz : whave0 = 0
      · intro rg hrg; simp [mrDict, hwhz] at hrg
      · cases dictPtr with
        | ptr db doff => intro rg hrg; simp [mrDict, hwhz] at hrg; subst rg; exact ⟨db, doff, rfl, Nat.pos_of_ne_zero hwhz, rfl⟩
        | _ => intro rg hrg; simp [mrDict] at hrg
    have hmrDict_not_st : ¬ TouchesBlock mrDict iw.stBid := by
      rcases hdict_or with hnull | ⟨⟨db, doff, dblk, hpt, hdb, hdp, hdin⟩, hdisj, _⟩
      · subst dictPtr
        cases whave0 <;> change ¬ TouchesBlock ([] : List (BlockId × Nat × Nat)) iw.stBid <;>
          exact touchesBlock_nil iw.stBid
      · have hptr : dictPtr = .ptr db doff := hpt
        subst dictPtr
        by_cases hwhz : whave0 = 0
        · have hnil : mrDict = [] := by simp [mrDict, hwhz]
          rw [hnil]
          exact touchesBlock_nil iw.stBid
        · rintro ⟨rg, hrg, hrb⟩
          simp [mrDict, hwhz] at hrg
          rcases hrg with ⟨_, rfl⟩
          change db = iw.stBid at hrb
          subst db
          exact hdisj iw.stBid rfl (by simp [InflateWitness.ownedList])
    -- 1. Join after `if (state->whave && dictionary != Z_NULL) { zmemcpy(...); zmemcpy(...); }`
    refine vcStmtListGen_if_join
      (fun s' => s'.regs = regs_gd ∧ s'.stack = [] ∧ s'.os = os ∧
        LocalEffect m s'.mem os os mrDict (fun _ => False) (fun _ => False) (fun _ => False)) ?_ ?_
    · by_cases hdo : whave0 ≠ 0 ∧ dictPtr ≠ .null
      · rcases hdo with ⟨hwh_nz, hdict_nn⟩
        rcases hdict_or with hbad | ⟨⟨db, doff, dblk, hpt, hdb, hdp, hdin⟩, hdisj_d, _⟩
        · exact False.elim (hdict_nn hbad)
        have hpt' : dictPtr = .ptr db doff := hpt
        subst dictPtr
        cases hwin_opt : iw.win? with
        | none => rw [hwin_opt] at hwin_match; exact False.elim (hwh_nz hwin_match.2.2.1)
        | some wb =>
          rw [hwin_opt] at hwin_match
          rcases hwin_match with ⟨hwlo, hwhi, hwin_rf, wblk, hwb, hwk, hwp, hwsz, hwal, hwin_st⟩
          rcases hwin_st with ⟨_, hbad, _⟩ | ⟨hwsz_eq, hwh_le, hwn_lt, hwh_imp, _⟩
          · exact False.elim (hwh_nz hbad)
          have hpow : 2 ^ wbits0 ≤ 32768 := by
            have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hwhi
            omega
          have hwh_le32768 : whave0 ≤ 32768 := by rw [hwsz_eq] at hwh_le; omega
          rw [Nat.min_eq_left hwh_le32768] at hdin
          have hwn_le_wh : wnext0 ≤ whave0 := by
            by_cases hlt : whave0 < wsize0
            · have := hwh_imp hlt; omega
            · omega
          have hne_db_wb : db ≠ wb := fun heq => hdisj_d db rfl (heq ▸ by simp [InflateWitness.ownedList, hwin_opt])
          have hne_db_st : db ≠ iw.stBid := fun heq => hdisj_d db rfl (heq ▸ by simp [InflateWitness.ownedList])
          have h0_doff : 0 ≤ doff.toInt := (inBounds_iff.mp hdin).1
          have hsz_doff : doff.toInt.toNat + whave0 ≤ dblk.size := (inBounds_iff.mp hdin).2
          have hlim_d := dblk.sizeLt; rw [ptrDiffLimit_val] at hlim_d
          have hlim_w := wblk.sizeLt; rw [ptrDiffLimit_val] at hlim_w
          have hwh_bv_nz : BitVec.ofNat IntKind.u32.bits whave0 ≠ 0 := by
            intro hz; have := congrArg BitVec.toNat hz
            simp [IntKind.bits, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hwh_lt32] at this; exact hwh_nz this
          refine vcExprR_logAnd_true ?_ ?_
          · refine vcExprR_arrow_readField?_schema hok_i rfl (by decide) (by decide) rfl rfl rfl
              (by zlib_schema_field_tac) (by decide)
              ((readField?_congr_block prog.tags (hmu.2 iw.stBid)).trans hwh_rf) ?_
            exact ⟨rfl, BitVec.ofNat IntKind.u32.bits whave0 ≠ 0, rfl, hwh_bv_nz⟩
          · vc_steps
            refine ⟨fun _ => ?_, fun hc => False.elim (hc (by decide))⟩
            refine ⟨fun _ => ?_, fun hc => False.elim (hc (by decide))⟩
            dsimp only [kJoinOf]
            -- First `zmemcpy(dictionary, state->window + state->wnext, state->whave - state->wnext)`
            let n1 : Nat := whave0 - wnext0
            have hn1_lt64 : n1 < 2 ^ 64 := by omega
            have hwn_eq_nat : (BitVec.ofNat IntKind.u32.bits wnext0).toNat = wnext0 := by
              simp [IntKind.bits, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hwn_lt32]
            have hwh_eq_nat : (BitVec.ofNat IntKind.u32.bits whave0).toNat = whave0 := by
              simp [IntKind.bits, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hwh_lt32]
            have hsub_nat : (BitVec.ofNat IntKind.u32.bits whave0 - BitVec.ofNat IntKind.u32.bits wnext0).toNat = n1 := by
              rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by rw [hwn_eq_nat, hwh_eq_nat]; exact hwn_le_wh)),
                hwh_eq_nat, hwn_eq_nat]
            have hgz_mcp : gEnv.lookup "memcpy" = none := h.base.gEnv_lookup_none "memcpy" (by decide)
            have hec_mcp : Sem.enumConst? prog.tags "memcpy" = none := by
              rw [h.prog_tags_eq]; exact enumConst_none_of_not_mem (by decide)
            simp only [hgz_mcp, hec_mcp, h.prog_fnProtos_memcpy]
            change match (inflateGetDictSpecs h userExt).toContracts "memcpy" with | none => False | some spec => _
            rw [hctr_mcp]; dsimp only [CallSpec.toCallContract]
            refine ⟨rfl, rfl, rfl, rfl, ?_⟩
            vc_step
            refine vcExprR_arrow_readField?_schema hok_i rfl (by decide) (by decide) rfl rfl rfl
              (by zlib_schema_field_tac) (by decide)
              ((readField?_congr_block prog.tags (hmu.2 iw.stBid)).trans hwin_rf) ?_
            refine vcExprR_arrow_readField?_schema hok_i rfl (by decide) (by decide) rfl rfl rfl
              (by zlib_schema_field_tac) (by decide)
              ((readField?_congr_block prog.tags (hmu.2 iw.stBid)).trans hwn_rf) ?_
            vc_steps
            simp only [Sem.applyBinary, CTy.isPtr, CTy.unqual, Sem.valAsInt?, IntKind.signed,
              Bool.true_or, Bool.false_eq_true, ↓reduceIte, Option.map]
            have hwin_add : Sem.evalPtrAdd zlibPointerConfig prog.tags m_chk (.ptr wb 0) (.int .u8) (wnext0 : Int) =
                some (.ptr wb (Int64.ofInt wnext0)) := by
              by_cases hkz : ((wnext0 : Int) == 0 && zlibPointerConfig.allowAddZeroAny)
              · have hwz : wnext0 = 0 := by simp at hkz; exact hkz.1
                subst hwz; simp [Sem.evalPtrAdd, zlibPointerConfig]
              · have hkz_f : ((wnext0 : Int) == 0 && zlibPointerConfig.allowAddZeroAny) = false := Bool.eq_false_iff.mpr hkz
                have hsz1 : sizeofTy prog.tags (.int .u8) = 1 := by
                  rw [sizeofTy_int]; simp [IntKind.bytes, IntKind.bits]
                have hwn_le_sz : wnext0 ≤ wblk.size := by omega
                unfold Sem.evalPtrAdd
                simp [hkz_f, (hmu.2 wb).trans hwb, hsz1, bind, Option.bind, guard, Pure.pure, hwn_le_sz]
            rw [hwn_eq_nat, hwin_add]; dsimp only
            refine vcExprR_arrow_readField?_schema hok_i rfl (by decide) (by decide) rfl rfl rfl
              (by zlib_schema_field_tac) (by decide)
              ((readField?_congr_block prog.tags (hmu.2 iw.stBid)).trans hwh_rf) ?_
            refine vcExprR_arrow_readField?_schema hok_i rfl (by decide) (by decide) rfl rfl rfl
              (by zlib_schema_field_tac) (by decide)
              ((readField?_congr_block prog.tags (hmu.2 iw.stBid)).trans hwn_rf) ?_
            vc_steps
            let src1Off : Int64 := Int64.ofInt wnext0
            have hsrc1Off : src1Off.toInt = wnext0 := int64_ofInt_toInt (by omega) (by omega)
            have hco1 : Sem.coerceCallArgs m_chk fmcp.paramTys fmcp.variadic
                [(.ptr db doff, .ptr (.typedef "Bytef" (.typedef "Byte" (.int .u8)))),
                 (.ptr wb src1Off, .ptr (.int .u8)),
                 (.int .u32 (BitVec.ofNat IntKind.u32.bits whave0 - BitVec.ofNat IntKind.u32.bits wnext0), .int .u32)] =
                some [.ptr db doff, .ptr wb src1Off, .int .u64 (BitVec.ofNat IntKind.u64.bits n1)] := by
              have hp_m : fmcp.paramTys = [.ptr .void, .ptr (.const_ .void), .int .u64] := rfl
              have hv_m : fmcp.variadic = false := rfl
              rw [hp_m, hv_m]
              simp only [Sem.coerceCallArgs, Sem.castVal, CTy.unqual, CTy.isVoid, CTy.intKind?,
                IntKind.signed, Sem.ofIntCast, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true,
                List.length_cons, List.length_nil, bind, Option.bind, guard, Pure.pure,
                List.zip, List.zipWith, List.mapM, List.mapM.loop, List.reverse, List.reverseAux]
              rw [hsub_nat, BitVec.ofInt_natCast IntKind.u64.bits n1]
            rw [hco1]; dsimp only
            have hrb1_ok : ∃ bs1, m_chk.readBytes wb src1Off (BitVec.ofNat 64 n1).toNat = some bs1 :=
              ⟨_, readBytes_of_bounds ((hmu.2 wb).trans hwb) (inBounds_iff.mpr ⟨by omega, by
                rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn1_lt64]; omega⟩)⟩
            obtain ⟨bs1, hrd1⟩ := hrb1_ok
            refine ⟨⟨db, wb, doff, src1Off, BitVec.ofNat 64 n1, bs1, rfl,
              by simp [Libc.ptrDisjointOrEq, hne_db_wb], hrd1,
              validWritableRange_iff.mpr ⟨dblk, (hmu.2 db).trans hdb, hdp,
                inBounds_iff.mpr ⟨h0_doff, by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn1_lt64]; omega⟩⟩⟩, ?_⟩
            intro rv_m1 m1 os1 hpo_m1
            rcases hpo_m1 with ⟨bd1, bs1', od1, os1', nn1, hargs1, rfl, rfl, hle1, hoth1, hwr1⟩
            injection hargs1 with h0 h12; injection h0 with h1 h2; subst h1 h2
            injection h12 with h3 h45; injection h3 with h4 h5; subst h4 h5
            injection h45 with h6; injection h6 with _ h7; subst h7
            obtain ⟨dblk1, hdb1, hwa1⟩ := hwr1 dblk bs1 ((hmu.2 db).trans hdb) hrd1
            -- Second `zmemcpy(dictionary + state->whave - state->wnext, state->window, state->wnext)`
            try dsimp only [RegEnv.lookup, List.lookup, beq_iff_eq, String.reduceEq, Bool.false_eq_true, ↓reduceIte, vcVarCont]
            simp only [hgz_mcp, hec_mcp, h.prog_fnProtos_memcpy]
            change match (inflateGetDictSpecs h userExt).toContracts "memcpy" with | none => False | some spec => _
            rw [hctr_mcp]; dsimp only [CallSpec.toCallContract]
            refine ⟨rfl, rfl, rfl, rfl, ?_⟩
            have hm1_st : m1.blocks iw.stBid = m.blocks iw.stBid := (hoth1 iw.stBid hne_db_st.symm).trans (hmu.2 iw.stBid)
            have hm1_wb : m1.blocks wb = some wblk := (hoth1 wb hne_db_wb.symm).trans ((hmu.2 wb).trans hwb)
            refine vcExprR_arrow_readField?_schema hok_i rfl (by decide) (by decide) rfl rfl rfl
              (by zlib_schema_field_tac) (by decide) ((readField?_congr_block prog.tags hm1_st).trans hwh_rf) ?_
            vc_steps
            simp only [Sem.applyBinary, CTy.isPtr, CTy.unqual, Sem.valAsInt?, IntKind.signed,
              Bool.true_or, Bool.false_eq_true, ↓reduceIte, Option.map]
            rw [hwh_eq_nat]
            have hmax1 : (max 1 (sizeofTy prog.tags (.typedef "Bytef" (.typedef "Byte" (.int .u8)))) : Int) = 1 := by
              rw [← sizeofTy_unqual]; dsimp only [CTy.unqual]; rw [sizeofTy_int]; rfl
            have hdict_add : Sem.evalPtrAdd zlibPointerConfig prog.tags m1 (.ptr db doff)
                (.typedef "Bytef" (.typedef "Byte" (.int .u8))) (whave0 : Int) =
                some (.ptr db (Int64.ofInt (doff.toInt + whave0))) := by
              have hnz : ((whave0 : Int) == 0 && zlibPointerConfig.allowAddZeroAny) = false := by simp [hwh_nz]
              have hg1 : 0 ≤ doff.toInt + (whave0 : Int) := by omega
              have hg2 : doff.toInt + (whave0 : Int) ≤ (dblk1.size : Int) := by rw [hwa1.1.1]; omega
              unfold Sem.evalPtrAdd
              simp only [hnz, Bool.false_eq_true, ↓reduceIte, hdb1, hmax1, Int.mul_one,
                decide_eq_true hg1, decide_eq_true hg2, Bool.and_self, bind, Option.bind, guard, Pure.pure]
            rw [hdict_add]; dsimp only [Option.map]
            refine vcExprR_arrow_readField?_schema hok_i rfl (by decide) (by decide) rfl rfl rfl
              (by zlib_schema_field_tac) (by decide) ((readField?_congr_block prog.tags hm1_st).trans hwn_rf) ?_
            vc_steps
            try unfold vcBinary
            simp only [CTy.unqual, CTy.isPtr, isFnCTy, Sem.applyBinary, Sem.valAsInt?,
              IntKind.signed, Bool.true_or, Bool.and_false, Bool.false_eq_true, ↓reduceIte, Option.map]
            rw [hwn_eq_nat]
            let midOff : Int64 := Int64.ofInt (doff.toInt + whave0)
            have hmidOff : midOff.toInt = doff.toInt + whave0 := int64_ofInt_toInt (by omega) (by omega)
            have hdict_sub : Sem.evalPtrAdd zlibPointerConfig prog.tags m1 (.ptr db midOff)
                (.typedef "Bytef" (.typedef "Byte" (.int .u8))) (-(wnext0 : Int)) =
                some (.ptr db (Int64.ofInt (doff.toInt + n1))) := by
              by_cases hkz : (-(wnext0 : Int) == 0 && zlibPointerConfig.allowAddZeroAny)
              · have hwz : wnext0 = 0 := by simp at hkz; omega
                subst hwz; simp [Sem.evalPtrAdd, zlibPointerConfig, midOff, n1]
              · have hkz_f : (-(wnext0 : Int) == 0 && zlibPointerConfig.allowAddZeroAny) = false := Bool.eq_false_iff.mpr hkz
                have hg1 : 0 ≤ midOff.toInt + -(wnext0 : Int) := by rw [hmidOff]; omega
                have hg2 : midOff.toInt + -(wnext0 : Int) ≤ (dblk1.size : Int) := by rw [hwa1.1.1, hmidOff]; omega
                unfold Sem.evalPtrAdd
                simp only [hkz_f, Bool.false_eq_true, ↓reduceIte, hdb1, hmax1, Int.mul_one,
                  decide_eq_true hg1, decide_eq_true hg2, Bool.and_self, bind, Option.bind, guard, Pure.pure,
                  Option.some.injEq, Val.ptr.injEq, true_and]
                congr 1; rw [hmidOff]; omega
            rw [hdict_sub]; dsimp only [Option.map]
            unfold vcCallArgs
            refine vcExprR_arrow_readField?_schema hok_i rfl (by decide) (by decide) rfl rfl rfl
              (by zlib_schema_field_tac) (by decide) ((readField?_congr_block prog.tags hm1_st).trans hwin_rf) ?_
            unfold vcCallArgs
            refine vcExprR_arrow_readField?_schema hok_i rfl (by decide) (by decide) rfl rfl rfl
              (by zlib_schema_field_tac) (by decide) ((readField?_congr_block prog.tags hm1_st).trans hwn_rf) ?_
            vc_steps
            let dst2Off : Int64 := Int64.ofInt (doff.toInt + n1)
            have hdst2Off : dst2Off.toInt = doff.toInt + n1 := int64_ofInt_toInt (by omega) (by omega)
            have hwn_lt64 : wnext0 < 2 ^ 64 := by omega
            have hco2 : Sem.coerceCallArgs m1 fmcp.paramTys fmcp.variadic
                [(.ptr db dst2Off, .ptr (.typedef "Bytef" (.typedef "Byte" (.int .u8)))),
                 (.ptr wb 0, .ptr (.int .u8)),
                 (.int .u32 (BitVec.ofNat IntKind.u32.bits wnext0), .int .u32)] =
                some [.ptr db dst2Off, .ptr wb 0, .int .u64 (BitVec.ofNat IntKind.u64.bits wnext0)] := by
              have hp_m : fmcp.paramTys = [.ptr .void, .ptr (.const_ .void), .int .u64] := rfl
              have hv_m : fmcp.variadic = false := rfl
              rw [hp_m, hv_m]
              simp only [Sem.coerceCallArgs, Sem.castVal, CTy.unqual, CTy.isVoid, CTy.intKind?,
                IntKind.signed, Sem.ofIntCast, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true,
                List.length_cons, List.length_nil, bind, Option.bind, guard, Pure.pure,
                List.zip, List.zipWith, List.mapM, List.mapM.loop, List.reverse, List.reverseAux]
              rw [hwn_eq_nat, BitVec.ofInt_natCast IntKind.u64.bits wnext0]
            rw [hco2]; dsimp only
            have hrb2_ok : ∃ bs2, m1.readBytes wb 0 (BitVec.ofNat 64 wnext0).toNat = some bs2 :=
              ⟨_, readBytes_of_bounds hm1_wb (inBounds_iff.mpr ⟨by decide, by
                rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hwn_lt64]; simp; omega⟩)⟩
            obtain ⟨bs2, hrd2⟩ := hrb2_ok
            refine ⟨⟨db, wb, dst2Off, 0, BitVec.ofNat 64 wnext0, bs2, rfl,
              by simp [Libc.ptrDisjointOrEq, hne_db_wb], hrd2,
              validWritableRange_iff.mpr ⟨dblk1, hdb1, hwa1.1.2.2.1.trans hdp,
                inBounds_iff.mpr ⟨by omega, by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hwn_lt64, hwa1.1.1]; omega⟩⟩⟩, ?_⟩
            intro rv_m2 m2 os2 hpo_m2
            rcases hpo_m2 with ⟨bd2, bs2', od2, os2', nn2, hargs2, rfl, rfl, hle2, hoth2, hwr2⟩
            injection hargs2 with h0 h12; injection h0 with h1 h2; subst h1 h2
            injection h12 with h3 h45; injection h3 with h4 h5; subst h4 h5
            injection h45 with h6; injection h6 with _ h7; subst h7
            obtain ⟨dblk2, hdb2, hwa2⟩ := hwr2 dblk1 bs2 hdb1 hrd2
            obtain ⟨_, _, _, _, hlen1⟩ := readBytes_spec hrd1
            obtain ⟨_, _, _, _, hlen2⟩ := readBytes_spec hrd2
            try dsimp only [List.length, Nat.sub_self, List.drop, List.take, List.map, Mem.freeStack]
            refine ⟨rfl, rfl, Nat.le_trans hmu.1 (Nat.le_trans hle1 hle2), rfl, ?_, ?_,
              fun _ h => False.elim h, ?_⟩
            · intro x _ hnt _ _
              have hne : x ≠ db := by
                intro heq
                subst x
                apply hnt
                refine ⟨(db, doff.toInt.toNat, doff.toInt.toNat + whave0), ?_, rfl⟩
                simp [mrDict, hwh_nz]
              exact (hoth2 x hne).trans ((hoth1 x hne).trans (hmu.2 x))
            · intro x blk hbx htm _
              rcases htm with ⟨rg, hrg, hrb⟩ | hf
              · simp [mrDict] at hrg
                rcases hrg with ⟨_, hrgeq⟩
                subst rg
                change db = x at hrb
                subst x
                rw [hdb] at hbx; cases hbx
                refine ⟨dblk2, hdb2, hwa1.1.trans hwa2.1, fun _ i hni => ?_⟩
                have hnot_in : i < doff.toInt.toNat ∨ doff.toInt.toNat + whave0 ≤ i := by
                  rcases Nat.lt_or_ge i doff.toInt.toNat with h1 | h1
                  · exact Or.inl h1
                  · rcases Nat.lt_or_ge i (doff.toInt.toNat + whave0) with h2 | h2
                    · exact False.elim (hni ⟨(db, doff.toInt.toNat, doff.toInt.toNat + whave0),
                        by simp [mrDict, hwh_nz], rfl, h1, h2⟩)
                    · exact Or.inr h2
                have heq21 : dblk2.bytes i = dblk1.bytes i := by
                  rw [hwa2.2 i, ite_eq_right_iff.mpr (fun ⟨h1, h2⟩ => False.elim (by
                    rw [hlen2, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hwn_lt64] at h2
                    have : dst2Off.toInt.toNat = doff.toInt.toNat + n1 := by omega
                    omega))]
                have heq10 : dblk1.bytes i = dblk.bytes i := by
                  rw [hwa1.2 i, ite_eq_right_iff.mpr (fun ⟨h1, h2⟩ => False.elim (by
                    rw [hlen1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn1_lt64] at h2
                    omega))]
                exact heq21.trans heq10
              · exact False.elim hf
            · intro x blk hnx hs2
              have hne : x ≠ db := fun heq => by subst heq; rw [hdb] at hnx; cases hnx
              rw [hoth2 x hne, hoth1 x hne, hmu.2 x, hnx] at hs2; cases hs2
      · -- Either `whave0 = 0` or `dictPtr = .null` -> `if` body skipped!
        by_cases hwh0_z : whave0 = 0
        · refine vcExprR_logAnd_false ?_
          refine vcExprR_arrow_readField?_schema hok_i rfl (by decide) (by decide) rfl rfl rfl
            (by zlib_schema_field_tac) (by decide)
            ((readField?_congr_block prog.tags (hmu.2 iw.stBid)).trans hwh_rf) ?_
          have hbv0 : BitVec.ofNat IntKind.u32.bits whave0 = 0 := by simp [hwh0_z]
          rw [hbv0]
          exact ⟨(0 : BVU32) ≠ 0, rfl, fun hc => hc rfl, fun hc => False.elim (hc rfl),
            fun _ => ⟨rfl, rfl, rfl, LocalEffect.mono
              (fun _ _ h => False.elim (inMutRanges_nil _ _ h))
              (fun _ h => False.elim (touchesBlock_nil _ h))
              (fun _ h => h) (fun _ h => h) (LocalEffect.of_roExt (MemUnchanged.roExt hmu))⟩⟩
        · have hdict_z : dictPtr = .null := Classical.byContradiction fun hnn => hdo ⟨hwh0_z, hnn⟩
          subst hdict_z
          have hwh_bv_nz : BitVec.ofNat IntKind.u32.bits whave0 ≠ 0 := by
            intro hz; have := congrArg BitVec.toNat hz
            simp [IntKind.bits, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hwh_lt32] at this; exact hwh0_z this
          refine vcExprR_logAnd_true ?_ ?_
          · refine vcExprR_arrow_readField?_schema hok_i rfl (by decide) (by decide) rfl rfl rfl
              (by zlib_schema_field_tac) (by decide)
              ((readField?_congr_block prog.tags (hmu.2 iw.stBid)).trans hwh_rf) ?_
            exact ⟨rfl, BitVec.ofNat IntKind.u32.bits whave0 ≠ 0, rfl, hwh_bv_nz⟩
          · vc_steps
            refine ⟨fun hc => False.elim (hc rfl), fun _ => ?_⟩
            exact ⟨fun hc => False.elim (hc rfl), fun _ => ⟨rfl,
              LocalEffect.mono
                (fun _ _ h => False.elim (inMutRanges_nil _ _ h))
                (fun _ h => False.elim (touchesBlock_nil _ h))
                (fun _ h => h) (fun _ h => h) (LocalEffect.of_roExt (MemUnchanged.roExt hmu))⟩⟩
    · -- Continuation: `if (dictLength != Z_NULL) *dictLength = state->whave; return Z_OK;`
      rintro ⟨regs1, stk1, m1, os1⟩ ⟨hregs1, hstk1, hos1, heff1⟩
      dsimp only at hregs1 hstk1 hos1 heff1
      rw [hregs1, hstk1, hos1]; dsimp only [regs_gd]
      obtain ⟨stblk0, hstb0, _⟩ := hiw.1
      have hm1_st : m1.blocks iw.stBid = m.blocks iw.stBid :=
        heff1.2.2.1 iw.stBid (by simp [hstb0]) hmrDict_not_st id id
      rcases hdlen_or with rfl | ⟨⟨lb, loff, lblk0, rfl, hlb0, hlp0, hlin0, hlal0⟩, _, _⟩
      · vc_steps
        refine ⟨fun hc => False.elim (hc rfl), fun _ => ?_⟩
        vc_steps
        have hlib1 : LibGlobalsOk prog gEnv m0 os0 m1 os := by
          refine LibGlobalsOk.of_localEffect_rw hlib heff1 ?_
          intro rg hrg
          obtain ⟨db, doff, hd_eq, hrb⟩ := hmrDict_ok rg hrg
          rcases hdict_or with hbad | ⟨⟨db', doff', dblk, hpt, hdb, hdp, _⟩, _, _⟩
          · rw [hbad] at hd_eq; cases hd_eq
          rw [hd_eq] at hpt; injection hpt with h1 _; subst h1; exact ⟨dblk, hrb ▸ hdb, hdp⟩
        exact ⟨rfl, hlib1, .ptr sb soff, dictPtr, .null, 0, rfl, rfl,
          Or.inr ⟨sb, soff, iw, mrDict, rfl, hiw, heff1, fun rg hrg => by
            rcases hmrDict_range rg hrg with ⟨db, doff, hdptr, hpos, hrange⟩
            exact Or.inl ⟨db, doff, hdptr, by rw [hwh0_f]; exact hpos, by rw [hwh0_f]; exact hrange⟩⟩⟩
      · vc_steps
        refine ⟨fun _ => ?_, fun hc => False.elim (hc (by decide))⟩
        vc_step; vc_step
        refine vcExprR_arrow_readField?_schema hok_i rfl (by decide) (by decide) rfl rfl rfl
          (by zlib_schema_field_tac) (by decide) ((readField?_congr_block prog.tags hm1_st).trans hwh_rf) ?_
        vc_steps
        -- Obtain updated `lblk1` at `lb` in `m1` (meta preserved even if `lb = db`!)
        obtain ⟨lblk1, hlb1, hmeta_l⟩ : ∃ lblk1, m1.blocks lb = some lblk1 ∧ BlockMetaEq lblk0 lblk1 := by
          by_cases htm : TouchesBlock mrDict lb
          · obtain ⟨b', hb', hm', _⟩ := heff1.2.2.2.1 lb lblk0 hlb0 (Or.inl htm) id
            exact ⟨b', hb', hm'⟩
          · exact ⟨lblk0, (heff1.2.2.1 lb (by simp [hlb0]) htm id id).trans hlb0, BlockMetaEq.refl lblk0⟩
        have hlen4 : (Mem.encodeInt .u32 (BitVec.ofNat IntKind.u32.bits whave0)).length = 4 := by
          rw [encodeInt_length]; rfl
        have hal1 : Mem.isAligned lblk1 loff IntKind.u32.align = true := by
          simpa [Mem.isAligned, alignofTy_int, hmeta_l.2.2.2.2] using hlal0
        have hin1 : Mem.inBounds lblk1 loff (Mem.encodeInt .u32 (BitVec.ofNat IntKind.u32.bits whave0)).length = true := by
          rw [hlen4]; simpa [Mem.inBounds, hmeta_l.1, sizeofTy_int, IntKind.bytes, IntKind.bits] using hlin0
        obtain ⟨m2, hwb2⟩ := writeBytes_eq_some hlb1 (hmeta_l.2.2.1.trans hlp0) hin1
        have hbv_wh : BitVec.ofInt IntKind.u32.bits ((BitVec.ofNat IntKind.u32.bits whave0).toNat : Int) =
            BitVec.ofNat IntKind.u32.bits whave0 := by
          dsimp [IntKind.bits]
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hwh_lt32]
        have hwr2 : Sem.writeVal m1 lb loff (.typedef "uInt" (.int .u32))
            (.int .u32 (BitVec.ofNat IntKind.u32.bits whave0)) = some m2 := by
          unfold Sem.writeVal
          simp only [CTy.isConst, Bool.not_false, CTy.unqual, CTy.intKind?, hlb1, hal1,
            valAsInt?, IntKind.signed, Bool.false_eq_true, ↓reduceIte, guard, bind, Option.bind, hbv_wh]
          exact hwb2
        refine ⟨⟨lblk1, hlb1⟩, (fun _ h => by cases h), ?_⟩
        dsimp only [Sem.assignOpToBin?, vcCast, vcPureCast?, Sem.castVal, CTy.isVoid, CTy.unqual,
          CTy.intKind?, Sem.ofIntCast, valIntNum, IntKind.signed]
        simp only [Bool.false_eq_true, ↓reduceIte, hbv_wh]
        refine ⟨⟨_, rfl⟩, ?_⟩
        rw [hwr2]
        vc_steps
        obtain ⟨hnext2, hoth2, _, _, lblk2, hb2', _, _, hlb2, hwa2⟩ := writeBytes_spec hwb2
        rw [hlb1] at hb2'; cases hb2'
        have heff2 : LocalEffect m1 m2 os os [(lb, loff.toInt.toNat, loff.toInt.toNat + 4)]
            (fun _ => False) (fun _ => False) (fun _ => False) := by
          refine ⟨by rw [hnext2]; exact Nat.le_refl _, rfl,
            fun x _ hnt _ _ => hoth2 x (fun heq => hnt ⟨_, .head _, heq.symm⟩),
            fun x blk hx htm _ => by
              rcases htm with ⟨r, hr, hrb⟩ | hf
              · simp at hr; subst hr; subst hrb; rw [hlb1] at hx; cases hx
                refine ⟨lblk2, hlb2, hwa2.1, fun _ i hni => ?_⟩
                rw [hwa2.2 i, ite_eq_right_iff.mpr (fun ⟨h1, h2⟩ => False.elim (by
                  rw [hlen4] at h2
                  exact hni ⟨_, .head _, rfl, h1, h2⟩))]
              · exact False.elim hf,
            fun _ h => False.elim h,
            fun x blk hn hs => by
              by_cases hxl : x = lb
              · subst hxl; rw [hlb1] at hn; cases hn
              · rw [hoth2 x hxl, hn] at hs; cases hs⟩
        have heff_tot : LocalEffect m m2 os os (mrDict ++ [(lb, loff.toInt.toNat, loff.toInt.toNat + 4)])
            (fun _ => False) (fun _ => False) (fun _ => False) := by
          have hr := heff1.trans heff2
          rcases hr with ⟨hn, _, hp, hm, _, hal⟩
          refine ⟨hn, rfl,
            fun x hs hnt _ _ => hp x hs hnt (by rintro (h | h | ⟨_, h⟩) <;> exact False.elim h) (by rintro (h | ⟨h, _⟩) <;> exact False.elim h),
            fun x bx hbx htm _ => by
              obtain ⟨bx', hbx', hmeta, hbytes⟩ := hm x bx hbx
                (htm.imp id fun h => False.elim h) (by rintro (h | ⟨h, _⟩) <;> exact False.elim h)
              exact ⟨bx', hbx', hmeta, fun _ i hni => hbytes (by rintro (h | h | ⟨_, h⟩) <;> exact False.elim h) i hni⟩,
            fun _ h => False.elim h,
            fun x bx hnx hs2 => by
              obtain ⟨hg, hlt, hdisj⟩ := hal x bx hnx hs2
              exact ⟨hg, hlt, hdisj.imp id fun ⟨ha, _⟩ => by rcases ha with ⟨h, _⟩ | h <;> exact False.elim h⟩⟩
        have hlib2 : LibGlobalsOk prog gEnv m0 os0 m2 os := by
          refine LibGlobalsOk.of_localEffect_rw hlib heff_tot ?_
          intro rg hrg
          rcases List.mem_append.mp hrg with h1 | h2
          · obtain ⟨db, doff, hd_eq, hrb⟩ := hmrDict_ok rg h1
            rcases hdict_or with hbad | ⟨⟨db', doff', dblk, hpt, hdb, hdp, _⟩, _, _⟩
            · rw [hbad] at hd_eq; cases hd_eq
            rw [hd_eq] at hpt; injection hpt with h1' _; subst h1'; exact ⟨dblk, hrb ▸ hdb, hdp⟩
          · simp at h2; subst h2; exact ⟨lblk0, hlb0, hlp0⟩
        exact ⟨rfl, hlib2, .ptr sb soff, dictPtr, .ptr lb loff, 0, rfl, rfl,
          Or.inr ⟨sb, soff, iw, mrDict ++ [(lb, loff.toInt.toNat, loff.toInt.toNat + 4)],
            rfl, hiw, heff_tot, fun rg hrg => by
              rcases List.mem_append.mp hrg with h1 | h2
              · rcases hmrDict_range rg h1 with ⟨db, doff, hdptr, hpos, hrange⟩
                exact Or.inl ⟨db, doff, hdptr, by rw [hwh0_f]; exact hpos, by rw [hwh0_f]; exact hrange⟩
              · simp at h2; subst h2; exact Or.inr ⟨lb, loff, rfl, rfl⟩⟩⟩

noncomputable def inflateGetDictSpec {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) :
    FrozenCallSpec prog zlibPointerConfig (zlibExt userExt)
      inflateTU_fn_inflateGetDictionary
      (InflateGetDictPre prog gEnv m0 os0) (InflateGetDictPost prog gEnv m0 os0) :=
  FrozenCallSpec.of_vcFn_localEffect (inflateGetDictSpecs h userExt)
    inflateTU_fn_inflateGetDictionary inflateGetDictAnn
    (InflateGetDictPre prog gEnv m0 os0) (InflateGetDictPost prog gEnv m0 os0)
    h.prog_fns_inflateGetDictionary inflateGetDictAnn_erase
    (fun p hp => by simp [inflateTU_fn_inflateGetDictionary] at hp; rcases hp with rfl | rfl | rfl <;> rfl)
    (Or.inl rfl)
    (by
      rintro m_clean m m' os os' args rv bs hslot
        ⟨_, sp0, dp0, lp0, rfl, hpre_or⟩ ⟨hos, _, sp1, dp1, lp1, r, hargs1, _, hpost_or⟩
      injection hargs1 with ha1 hrest; injection hrest with ha2 hrest2; injection hrest2 with ha3
      subst ha1 ha2 ha3 hos
      rcases hpost_or with hmu | ⟨sb, so, iw, mr, rfl, _, heff, hmr_ranges⟩
      · exact ⟨[], (fun _ => False), (fun _ => False), (fun _ => False),
          LocalEffect.of_roExt (MemUnchanged.roExt hmu), fun x _ => ⟨touchesBlock_nil x, id⟩⟩
      · have hmr_ok : ∀ rg ∈ mr, (∃ db doff, dp0 = .ptr db doff ∧ rg.1 = db) ∨
            (∃ lb loff, lp0 = .ptr lb loff ∧ rg.1 = lb) := by
          intro rg hrg
          rcases hmr_ranges rg hrg with ⟨db, doff, hdptr, _, hrange⟩ | ⟨lb, loff, hlptr, hrange⟩
          · exact Or.inl ⟨db, doff, hdptr, congrArg Prod.fst hrange⟩
          · exact Or.inr ⟨lb, loff, hlptr, congrArg Prod.fst hrange⟩
        rcases hpre_or with hbad | ⟨_, _, _, _, _, _, _, _, _, hdict_or, hdlen_or⟩
        · cases hbad
        refine ⟨mr, (fun _ => False), (fun _ => False), (fun _ => False), heff, fun x hx => ⟨?_, id⟩⟩
        rintro ⟨rg, hrg, hrx⟩
        rcases hmr_ok rg hrg with ⟨db, doff, hd_eq, hrb⟩ | ⟨lb, loff, hl_eq, hrb⟩
        · rcases hdict_or with hbad | ⟨⟨_, _, dblk, hpt, hdb, _⟩, _, _⟩
          · rw [hbad] at hd_eq; cases hd_eq
          rw [hd_eq] at hpt; injection hpt with h1 _; subst h1
          exact hslot.not_mem_of_some hdb (hrb ▸ hrx ▸ hx)
        · rcases hdlen_or with hbad | ⟨⟨_, _, lblk, hpt, hlb, _⟩, _, _⟩
          · rw [hbad] at hl_eq; cases hl_eq
          rw [hl_eq] at hpt; injection hpt with h1 _; subst h1
          exact hslot.not_mem_of_some hlb (hrb ▸ hrx ▸ hx))
    (by
      rintro m0' m1 m2 os0' os' args rv hle hblks ⟨hos, hlib, sp, dp, lp, r, hargs, hret, hdisj⟩
      exact ⟨hos, LibGlobalsOk.congr_blocks hblks hlib, sp, dp, lp, r, hargs, hret, hdisj.imp
        (fun hmu => ⟨Nat.le_trans hmu.1 hle, fun b => (hblks b).trans (hmu.2 b)⟩)
        (fun ⟨sb, so, iw, mr, h1, hiw, heff, hmr⟩ => ⟨sb, so, iw, mr, h1, hiw, heff.post_ext hle hblks, hmr⟩)⟩)
    (by
      rintro m_clean m os args bs hslot ⟨hlib, sp, dp, lp, rfl, hor⟩
      refine ⟨hslot.libGlobalsOk hlib, sp, dp, lp, rfl, hor.imp id fun ⟨sb, so, iw, wh, h1, hiw, hn_sb, hfr, hwh, hdo, hlo⟩ => by
        subst h1
        have hsb_some : (m_clean.blocks sb).isSome = true := by
          have hst0 := hiw.2.2.1
          cases hsb_b : m_clean.blocks sb with
          | some _ => rfl
          | none =>
            exfalso; unfold readField? Sem.readVal Mem.readBytes at hst0
            cases hfl : fieldLayout? prog.tags (.structTy "z_stream_s") "state" with
            | none => simp [hfl] at hst0
            | some fl =>
              simp only [hfl, bind, Option.bind] at hst0
              cases hu : fl.2.unqual <;> simp [hu, hsb_b, CTy.intKind?, CTy.unqual] at hst0
              exact hn_sb (hst0.1 ▸ by simp [InflateWitness.ownedList])
        obtain ⟨_, hstb0, _⟩ := hiw.1
        exact ⟨sb, so, iw, wh, rfl, hslot.inflateStateInv hsb_some hiw, hn_sb, hfr,
          (readNatField?_congr_block prog.tags (hslot.agree iw.stBid (hslot.not_mem_of_some hstb0))).trans hwh,
          hdo.imp id fun ⟨⟨db, doff, dblk, hpt, hdb, hdp, hdin⟩, hd, hs⟩ =>
            ⟨⟨db, doff, dblk, hpt, hslot.blocks_eq_of_some hdb, hdp, hdin⟩, hd, hs⟩,
          hlo.imp id fun ⟨⟨lb, loff, lblk, hpt, hlb, hlp, hlin, hlal⟩, hl, hs⟩ =>
            ⟨⟨lb, loff, lblk, hpt, hslot.blocks_eq_of_some hlb, hlp, hlin, hlal⟩, hl, hs⟩⟩⟩)
    (by
      rintro m_clean m m_after os os' args rv bs hslot _
        ⟨hlib_c, sp0, dp0, lp0, rfl, hpre_or⟩ ⟨rfl, hlib_a, sp1, dp1, lp1, r, hargs1, hret, hpost_or⟩
      injection hargs1 with ha1 hrest; injection hrest with ha2 hrest2; injection hrest2 with ha3
      subst ha1 ha2 ha3
      refine ⟨rfl, hslot.drop_libGlobalsOk hlib_c hlib_a, sp0, dp0, lp0, r, rfl, hret, ?_⟩
      rcases hpost_or with hmu | ⟨sb, so, iw, mr, rfl, hiw_m, heff, hmr⟩
      · exact Or.inl (hslot.drop_memBlocksUnchanged hmu)
      · rcases hpre_or with hbad | ⟨sb0, so0, iw0, _, hpt, hiw0, hn_sb, _⟩
        · cases hbad
        injection hpt with h1 h2; subst h1 h2
        have hsb_some : (m_clean.blocks sb).isSome = true := by
          have hst0 := hiw0.2.2.1
          cases hsb_b : m_clean.blocks sb with
          | some _ => rfl
          | none =>
            exfalso; unfold readField? Sem.readVal Mem.readBytes at hst0
            cases hfl : fieldLayout? prog.tags (.structTy "z_stream_s") "state" with
            | none => simp [hfl] at hst0
            | some fl =>
              simp only [hfl, bind, Option.bind] at hst0
              cases hu : fl.2.unqual <;> simp [hu, hsb_b, CTy.intKind?, CTy.unqual] at hst0
              exact hn_sb (hst0.1 ▸ by simp [InflateWitness.ownedList])
        have := hiw_m.toPreReset.unique (hslot.inflateStateInv hsb_some hiw0).toPreReset; subst this
        obtain ⟨_, hstb0, _⟩ := hiw0.1
        have hwh_eq : readNatField? prog.tags m_clean (.ptr iw.stBid 0) "inflate_state" "whave" =
            readNatField? prog.tags m (.ptr iw.stBid 0) "inflate_state" "whave" :=
          readNatField?_congr_block prog.tags (Eq.symm (hslot.agree iw.stBid (hslot.not_mem_of_some hstb0)))
        exact Or.inr ⟨sb, so, iw, mr, rfl, hiw0, heff.post_drop hslot (fun _ _ h => False.elim h),
          fun rg hrg => by
            rcases hmr rg hrg with ⟨db, doff, hdptr, hpos, hrange⟩ | ⟨lb, loff, hlptr, hrange⟩
            · exact Or.inl ⟨db, doff, hdptr, by rw [hwh_eq]; exact hpos,
                by rw [hwh_eq]; exact hrange⟩
            · exact Or.inr ⟨lb, loff, hlptr, hrange⟩⟩)
    (inflateGetDict_vcFn h userExt)

/-- End-to-end public API safety (`ContractSafe`) for `Zlib.Inflate.inflateGetDictionary_contract`! -/
private theorem inflateGetDict_stream_field_frame
    {prog : Prog} {gEnv : Env} {m0 m m' : Mem} {os0 os : OSState}
    {sb : BlockId} {mr : List (BlockId × Nat × Nat)}
    (h : InitLibzAllProps prog gEnv m0 os0)
    (heff : LocalEffect m m' os os mr (fun _ => False) (fun _ => False) (fun _ => False))
    (cell : TypedCell prog.tags m (.ptr sb 0) (.structTy "z_stream_s"))
    (hne : sb ≠ os.errnoBlk)
    (habove : ∀ rg ∈ mr, rg.1 = sb → 112 ≤ rg.2.1)
    {fld : String} {fd : FieldDesc} (hfd : zStreamSchema.field? fld = some fd) :
    readField? prog.tags m' (.ptr sb 0) "z_stream_s" fld =
      readField? prog.tags m (.ptr sb 0) "z_stream_s" fld := by
  have layout := zStreamLayoutOK_of_init h
  obtain ⟨_, _, blk, hp, hb, _, hin, _⟩ := cell
  cases hp
  obtain ⟨hmem, _⟩ := StructSchema.field?_mem hfd
  have hfits := (layout.fieldMeta hmem).2.1
  have hsize := (layout.fieldSizesAligns fd hmem).1
  have hschema : zStreamSchema.size = 112 := rfl
  rw [hschema] at hfits
  have hfl := layout.fieldLayout?_some (sty := .structTy "z_stream_s") rfl hfd
  apply Zlib.Proof.GzlibCore.readField?_eq_of_osLocalEffect_ranges (LocalEffect.to_osLocalEffect heff)
    hb hne (fun x => x) (fun _ => rfl) hfl
  · have hlim := blk.sizeLt
    rw [ptrDiffLimit_val] at hlim
    have hsz : sizeofTy prog.tags (.structTy "z_stream_s") = 112 := layout.sizeEq
    rw [hsz] at hin
    have hbnd := inBounds_iff.mp hin
    have ho : (Int64.ofInt (fd.off : Int)).toInt = (fd.off : Int) :=
      int64_ofInt_toInt (by omega) (by omega)
    simp only [show (0 : Int64).toInt = 0 from rfl, Int.zero_add, ho]
    omega
  · intro rg hrg hrb
    have hab := habove rg hrg hrb
    have hlim := blk.sizeLt
    rw [ptrDiffLimit_val] at hlim
    have hsz : sizeofTy prog.tags (.structTy "z_stream_s") = 112 := layout.sizeEq
    rw [hsz] at hin
    have hbnd := inBounds_iff.mp hin
    have ho : (Int64.ofInt (fd.off : Int)).toInt = (fd.off : Int) :=
      int64_ofInt_toInt (by omega) (by omega)
    simp only [show (0 : Int64).toInt = 0 from rfl, Int.zero_add, ho]
    exact Or.inr (by omega)

private theorem inflateGetDict_slice_above_stream
    {b : BlockId} {off : Int64} {n : Nat}
    (hsep : SeparatedSlices (.ptr b off) n (.ptr b 0) 112)
    (hoff : 0 ≤ off.toInt) (hn : 0 < n) : 112 ≤ off.toInt.toNat := by
  rcases hsep with hzero | hkzero | hdisj
  · omega
  · omega
  · have hdisj' : b ≠ b ∨ off.toInt + (n : Int) ≤ 0 ∨ 112 ≤ off.toInt := by
      simpa [Machine.DisjointByteRanges] using hdisj
    rcases hdisj' with hneq | hbefore | habove
    · exact False.elim (hneq rfl)
    · omega
    · omega

theorem inflateGetDictionary_safe {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {userWrite : BlockSet} {userExt : ExtHandler}
    (h : InitLibzAllProps prog gEnv m0 os0) :
    Zlib.Spec.ContractSafe prog gEnv (Zlib.Spec.zlibExt userExt)
      (ZlibInv prog gEnv m0 os0) userWrite Zlib.Inflate.inflateGetDictionary_contract := by
  let fspec := inflateGetDictSpec h userExt
  refine vcCallSafeSpec_to_ContractSafe h.prog_fns_inflateGetDictionary rfl ⟨rfl, rfl⟩
    h.prog_fnProtos_inflateGetDictionary rfl
    (fun p hp => by simp [inflateTU_fn_inflateGetDictionary] at hp; rcases hp with rfl | rfl | rfl <;> simp [IsSimpleParamTy, CTy.unqual])
    fspec.spec.toSafeSpec fspec.sym_eq fspec.variadic_eq fspec.retTy_eq
    (by dsimp only [CallSpec.toSafeSpec]; rw [fspec.paramTys_eq])
    (fun v owned m os args hInv hcp hawt _ _ => by
      obtain ⟨strm, dict, dlen, rfl, _, _, _⟩ := argsWellTyped_3 hawt
      rcases hcp with ⟨hsa, hdw, hopt_dl, hdisj_dl, hpd_dl⟩
      dsimp only [CallSpec.toSafeSpec]; rw [fspec.pre_eq]
      refine ⟨hInv.toLibGlobalsOk, strm, dict, dlen, rfl, ?_⟩
      rcases hsa with rfl | ⟨⟨sb, rfl⟩, ⟨sb', hpb, hhas⟩, _, _⟩
      · exact Or.inl rfl
      · simp only [PtrBlock, Option.some.injEq] at hpb; subst hpb
        obtain ⟨_, _, sw, _, _, _, _, _, _, _, _, hk, hsw_inv, hnot_sb, hsw_own, hfr⟩ := hInv.lookup_stream hhas
        cases sw with
        | deflate _ | inflateBack _ => cases hk
        | inflate iw =>
          rcases hsw_inv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 with
            ⟨_, wb, ws, wh, _, _, _, _, _, _, _, hwh_f, _, _, _, _, _, hwb_ok, _, _, _, hwm⟩
          have hwh_le32768 : wh ≤ 32768 := by
            cases hw : iw.win? with
            | none => rw [hw] at hwm; omega
            | some wbid =>
              rw [hw] at hwm; rcases hwm with ⟨_, h15, _, _, _, _, _, _, _, hst⟩
              have hpow : 2 ^ wb ≤ 32768 := by have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) h15; omega
              rcases hst with ⟨_, h0, _⟩ | ⟨hweq, hle, _⟩ <;> omega
          refine Or.inr ⟨sb, 0, iw, wh, rfl, hsw_inv, fun hm => hnot_sb (hsw_own sb hm), hfr, hwh_f, ?_, ?_⟩
          · rcases hdw with rfl | ⟨hdisj_d, hsep_d, hwr_d⟩
            · exact Or.inl rfl
            · right
              have hmin : min wh 32768 = wh := Nat.min_eq_left hwh_le32768
              have hst_eq := hsw_inv.2.2.1
              simp only [Bool.false_eq_true, ↓reduceIte, hst_eq, Option.getD_some, hwh_f] at hwr_d hsep_d
              refine ⟨hwr_d, fun b hpb_d hown_b => hdisj_d b hpb_d (hsw_own b hown_b), ?_⟩
              exact hsep_d
          · rcases hopt_dl with rfl | htc_dl
            · exact Or.inl rfl
            · right; exact ⟨htc_dl, fun b hpb_l hm => hdisj_dl b hpb_l (hsw_own b hm), hpd_dl⟩)
    (fun v owned m os args ret m' os' hInv hcp hawt hdo hmodStream hpo => ?_)
  obtain ⟨strm, dict, dlen, rfl, _, _, _⟩ := argsWellTyped_3 hawt
  dsimp only [CallSpec.toSafeSpec] at hpo; rw [fspec.post_eq] at hpo
  rcases hpo with ⟨rfl, _, strm1, dict1, dlen1, r, hargs1, rfl, hpost_or⟩
  injection hargs1 with ha1 hrest; injection hrest with ha2 hrest2; injection hrest2 with ha3
  subst ha1 ha2 ha3
  rcases hpost_or with hmu | ⟨sb, so, iw, mr, rfl, hiw, heff, hmr_ranges⟩
  · refine ⟨.int .i32 r, C99.Proof.castVal_int_self m' .i32 r,
      [], (fun _ => False), (fun _ => False), (fun _ => False), owned, v,
      LocalEffect.to_osLocalEffect (LocalEffect.of_roExt (MemUnchanged.roExt hmu)),
      (fun b _ htm => by rcases htm with h | h | h; exact False.elim (touchesBlock_nil b h); exact False.elim h; exact False.elim h),
      (fun _ h => False.elim h), (fun _ ho => Or.inl ho), rfl, hInv.roExt (MemUnchanged.roExt hmu)⟩
  · have hmr_ok : ∀ rg ∈ mr, (∃ db doff, dict = .ptr db doff ∧ rg.1 = db) ∨
        (∃ lb loff, dlen = .ptr lb loff ∧ rg.1 = lb) := by
      intro rg hrg
      rcases hmr_ranges rg hrg with ⟨db, doff, hdptr, _, hrange⟩ | ⟨lb, loff, hlptr, hrange⟩
      · exact Or.inl ⟨db, doff, hdptr, congrArg Prod.fst hrange⟩
      · exact Or.inr ⟨lb, loff, hlptr, congrArg Prod.fst hrange⟩
    rcases hcp with ⟨hsa, hdw, hopt_dl, hdisj_dl, hpd_dl⟩
    rcases hsa with hbad | ⟨⟨sb', hzp⟩, ⟨sb'', hpb, hhas⟩, hcell, _⟩
    · cases hbad
    injection hzp with h1 h2; subst h1 h2; simp only [PtrBlock, Option.some.injEq] at hpb; subst hpb
    have hmr_rw : ∀ rg ∈ mr, ∃ blk, m.blocks rg.1 = some blk ∧ blk.perm = .rw := by
      intro rg hrg
      rcases hmr_ok rg hrg with ⟨db, doff, rfl, hrb⟩ | ⟨lb, loff, rfl, hrb⟩
      · rcases hdw with hbad | ⟨_, _, ⟨_, _, dblk, hpt, hdb, hdp, _⟩⟩
        · cases hbad
        cases hpt; exact ⟨dblk, hrb ▸ hdb, hdp⟩
      · rcases hopt_dl with hbad | ⟨_, _, lblk, hpt, hlb, hlp, _, _⟩
        · cases hbad
        cases hpt; exact ⟨lblk, hrb ▸ hlb, hlp⟩
    have hmr_not_own : ∀ b, TouchesBlock mr b → ¬ owned b := by
      rintro b ⟨rg, hrg, hrb⟩; subst hrb
      rcases hmr_ok rg hrg with ⟨db, doff, rfl, hrb⟩ | ⟨lb, loff, rfl, hrb⟩
      · rcases hdw with hbad | ⟨hdisj_d, _, _⟩; cases hbad; exact hrb ▸ hdisj_d db rfl
      · exact hrb ▸ hdisj_dl lb rfl
    rcases hiw.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 with
      ⟨_, wb, ws, wh, _, _, _, _, _, _, _, hwh_f, _, _, _, _, _, hwb_ok, _, _, _, hwm⟩
    have hwh_le32768 : wh ≤ 32768 := by
      cases hw : iw.win? with
      | none => rw [hw] at hwm; omega
      | some wbid =>
        rw [hw] at hwm; rcases hwm with ⟨_, h15, _, _, _, _, _, _, _, hst⟩
        have hpow : 2 ^ wb ≤ 32768 := by have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) h15; omega
        rcases hst with ⟨_, h0, _⟩ | ⟨hweq, hle, _⟩ <;> omega
    have hmin : min wh 32768 = wh := Nat.min_eq_left hwh_le32768
    have layout := zStreamLayoutOK_of_init h
    have habove_ranges : ∀ rg ∈ mr, rg.1 = sb → 112 ≤ rg.2.1 := by
      intro rg hrg hrb
      rcases hmr_ranges rg hrg with ⟨db, doff, hdptr, hpos, hrange⟩ | ⟨lb, loff, hlptr, hrange⟩
      · have hdbsb : db = sb := by rw [hrange] at hrb; exact hrb
        subst db
        rw [hrange]
        rcases hdw with hbad | ⟨_, hsep_d, hwr_d⟩
        · rw [hbad] at hdptr; cases hdptr
        have hst_eq := hiw.2.2.1
        simp only [Bool.false_eq_true, ↓reduceIte, hst_eq, Option.getD_some, hwh_f] at hsep_d
        rw [hmin, hdptr] at hsep_d
        have hs : sizeofTy prog.tags (.structTy "z_stream_s") = 112 := (zStreamLayoutOK_of_init h).sizeEq
        have hsep : SeparatedSlices (.ptr sb doff) wh (.ptr sb 0) 112 := by
          rwa [hs] at hsep_d
        rcases hwr_d with ⟨_, _, _, hpt, _, _, hin⟩
        rw [hdptr] at hpt
        cases hpt
        have hpos_wh : 0 < wh := by simpa [hwh_f] using hpos
        exact inflateGetDict_slice_above_stream hsep (inBounds_iff.mp hin).1 hpos_wh
      · have hlbsb : lb = sb := by rw [hrange] at hrb; exact hrb
        subst lb
        rw [hrange]
        rw [hlptr] at hpd_dl
        have hsep : SeparatedSlices (.ptr sb loff) 4 (.ptr sb 0) 112 := by
          have hs : sizeofTy prog.tags (.structTy "z_stream_s") = 112 := (zStreamLayoutOK_of_init h).sizeEq
          have hw : sizeofTy prog.tags (.int .u32) = 4 := sizeofTy_int _ _
          simpa only [hs, hw] using hpd_dl
        rw [hlptr] at hopt_dl
        rcases hopt_dl with hbad | htc_dl
        · cases hbad
        rcases htc_dl with ⟨_, _, _, hpt, _, _, hin, _⟩
        cases hpt
        exact inflateGetDict_slice_above_stream hsep (inBounds_iff.mp hin).1 (by decide)
    have hmr_stream : ∀ b k, (b, k) ∈ v.streams → ¬ TouchesBlock mr b ∨
        ∀ fld ∈ ["state", "zalloc", "zfree", "opaque", "adler", "data_type"],
          readField? prog.tags m' (.ptr b 0) "z_stream_s" fld = readField? prog.tags m (.ptr b 0) "z_stream_s" fld := by
      intro b k hbk
      by_cases hhit : TouchesBlock mr b
      · right
        obtain ⟨rg, hrg, hrb⟩ := hhit
        have hb_eq : b = sb := by
          rcases hmr_ok rg hrg with ⟨db, _, hdptr, hrgb⟩ | ⟨lb, _, hlptr, hrgb⟩
          · have hdbb : db = b := hrgb.symm.trans hrb
            have hbk_db : (db, k) ∈ v.streams := by rw [hdbb]; exact hbk
            have hms := hmodStream db k hbk_db
              (by simp [Zlib.Inflate.inflateGetDictionary_contract, writes, PtrBlock, hdptr, hdbb])
            simp only [List.getElem?_cons_zero, Option.bind_some, PtrBlock, Option.some.injEq] at hms
            exact hdbb.symm.trans hms.2.symm
          · have hlbb : lb = b := hrgb.symm.trans hrb
            have hbk_lb : (lb, k) ∈ v.streams := by rw [hlbb]; exact hbk
            have hms := hmodStream lb k hbk_lb
              (by simp [Zlib.Inflate.inflateGetDictionary_contract, writes, PtrBlock, hlptr, hlbb])
            simp only [List.getElem?_cons_zero, Option.bind_some, PtrBlock, Option.some.injEq] at hms
            exact hlbb.symm.trans hms.2.symm
        have hstream_sb : (sb, k) ∈ v.streams := by rw [← hb_eq]; exact hbk
        intro fld hfld
        have hfd : ∃ fd, zStreamSchema.field? fld = some fd := by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hfld
          rcases hfld with rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨_, rfl⟩
        obtain ⟨fd, hfd⟩ := hfd
        have layout := zStreamLayoutOK_of_init h
        simpa only [hb_eq] using
          (inflateGetDict_stream_field_frame h heff hcell (hInv.stream_ne_errno hstream_sb)
            habove_ranges hfd)
      · exact Or.inl hhit
    have hInv' := ZlibInv.mut_user_ranges (hmr_err := fun ⟨rg, hrg, hrb⟩ => by rcases hmr_ok rg hrg with ⟨x, xo, rfl, hx⟩ | ⟨x, xo, rfl, hx⟩ <;> exact hdo (.ptr x xo) (by simp) x rfl (Or.inl (hx ▸ hrb))) hInv heff hmr_rw hmr_not_own hmr_stream (fun _ h => False.elim h)
    refine ⟨.int .i32 r, C99.Proof.castVal_int_self m' .i32 r,
      mr, (fun _ => False), (fun _ => False), (fun _ => False), owned, v,
      LocalEffect.to_osLocalEffect heff,
      (fun b _ htm => by
        rcases htm with ⟨rg, hrg, hrb⟩ | h | h
        · subst hrb
          rcases hmr_ok rg hrg with ⟨db, doff, rfl, hrb⟩ | ⟨lb, loff, rfl, hrb⟩
          · exact Or.inr (Or.inr (Or.inl ⟨.ptr db doff, .head _, by simp [PtrBlock, hrb]⟩))
          · exact Or.inr (Or.inr (Or.inl ⟨.ptr lb loff, .tail _ (.head _), by simp [PtrBlock, hrb]⟩))
        · exact False.elim h
        · exact False.elim h),
      (fun _ h => False.elim h), (fun _ ho => Or.inl ho), rfl, hInv'⟩


/-! ## 5. Shared `LocalEffect` & `LibGlobalsOk` Combinators for Downstream Inflate Modules -/

theorem _root_.Zlib.Proof.LibGlobalsOk.of_roExt {prog : Prog} {gEnv : Env}
    {m0 m1 m2 : Mem} {os0 os : OSState}
    (hlib : LibGlobalsOk prog gEnv m0 os0 m1 os) (hro : ROExt m1 m2) :
    LibGlobalsOk prog gEnv m0 os0 m2 os :=
  hlib.roExt hro

theorem _root_.Zlib.Proof.PreservesOutsideRange.of_roExt {m m' : Mem} {b : BlockId} {off : Int64} {len : Nat}
    (hro : ROExt m m') : PreservesOutsideRange m m' b off len :=
  ⟨fun blk hb => ⟨blk, (hro.2.1 b (lt_nextBlock_of_some hb)).trans hb, rfl, rfl, rfl, rfl, rfl⟩,
   fun blk hb => ⟨blk, (hro.2.1 b (lt_nextBlock_of_some hb)).trans hb, fun _ _ => rfl⟩⟩

theorem _root_.Zlib.Spec.NoHeapLeak.of_roExt {m m' : Mem} {owned' : BlockSet}
    (hro : ROExt m m') : NoHeapLeak m m' owned' := by
  intro b blk hs hk
  by_cases hlt : b < m.nextBlock
  · left; rw [← hro.2.1 b hlt]; simp [hs]
  · obtain ⟨hgl, _⟩ := hro.2.2 b blk (Nat.le_of_not_lt hlt) hs
    rw [hk] at hgl; cases hgl

theorem _root_.Zlib.Proof.LibGlobalsOk.of_localEffect_heaps {prog : Prog} {gEnv : Env}
    {m0 m m' : Mem} {os0 os os' : OSState}
    {mr : List (BlockId × Nat × Nat)} {mb a f : BlockId → Prop}
    (hlib : LibGlobalsOk prog gEnv m0 os0 m os)
    (heff : LocalEffect m m' os os' mr mb a f)
    (hmb_fresh : ∀ b, mb b → (m0.blocks b).isNone = true ∧ b ≠ os0.errnoBlk)
    (hmr_rw : ∀ r ∈ mr, ∃ blk, m.blocks r.1 = some blk ∧ blk.perm = .rw) :
    LibGlobalsOk prog gEnv m0 os0 m' os' := by
  refine LocalEffect.to_libGlobalsOk hlib heff (fun b hm0b hne => ?_)
  obtain ⟨blk0, hb0⟩ := Option.isSome_iff_exists.mp hm0b
  have hm_eq : m.blocks b = some blk0 := (hlib.2.2.roGlobals b hm0b hne).trans hb0
  obtain ⟨hro0, hgl0⟩ := hlib.2.1.1 b blk0 hb0 hne
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨r, hr, rfl⟩
    obtain ⟨blk, hb, hperm⟩ := hmr_rw r hr
    rw [hm_eq] at hb; injection hb with hbeq; subst hbeq
    rw [hro0] at hperm; cases hperm
  · intro hmb
    have hnone := (hmb_fresh b hmb).1
    simp [hb0] at hnone
  · intro hf
    obtain ⟨blk, hb, hkind, _⟩ := heff.2.2.2.2.1 b hf
    rw [hm_eq] at hb; injection hb with hbeq; subst hbeq
    rw [hgl0] at hkind; cases hkind

abbrev _root_.Zlib.Proof.LibGlobalsOk.of_localEffect_heaps_rw :=
  @_root_.Zlib.Proof.LibGlobalsOk.of_localEffect_heaps

theorem _root_.VCGen.LocalEffect.trans_same {m1 m2 m3 : Mem} {os : OSState}
    {mr : List (BlockId × Nat × Nat)} {mb : BlockId → Prop}
    (h12 : LocalEffect m1 m2 os os mr mb (fun _ => False) (fun _ => False))
    (h23 : LocalEffect m2 m3 os os mr mb (fun _ => False) (fun _ => False)) :
    LocalEffect m1 m3 os os mr mb (fun _ => False) (fun _ => False) := by
  rcases h12.trans h23 with ⟨hn, _, hp, hm, _, hal⟩
  refine ⟨hn, rfl, ?_, ?_, fun _ h => False.elim h, ?_⟩
  · intro b hs hnt hnm _
    exact hp b hs (fun ht => by rw [touchesBlock_append] at ht; exact ht.elim hnt hnt)
      (by rintro (h | h | ⟨_, h⟩); exact hnm h; exact hnm h; exact False.elim h)
      (by rintro (h | ⟨h, _⟩) <;> exact False.elim h)
  · intro b blk hb htm _
    obtain ⟨blk', hb', hmeta, hbytes⟩ := hm b blk hb
      (htm.imp (fun ht => touchesBlock_append.mpr (Or.inl ht)) (fun h => Or.inl h))
      (by rintro (h | ⟨h, _⟩) <;> exact False.elim h)
    refine ⟨blk', hb', hmeta, fun hnm i hni => hbytes ?_ i ?_⟩
    · rintro (h | h | ⟨_, h⟩); exact hnm h; exact hnm h; exact False.elim h
    · intro hi; rw [inMutRanges_append] at hi; exact hi.elim hni hni
  · intro b blk hn hs
    obtain ⟨hge, hlt, hor⟩ := hal b blk hn hs
    exact ⟨hge, hlt, hor.imp id fun ⟨ha, _⟩ => by rcases ha with ⟨h, _⟩ | h <;> exact False.elim h⟩

theorem _root_.VCGen.LocalEffect.step_roExt_left {m1 m2 m3 : Mem} {os : OSState}
    {mr : List (BlockId × Nat × Nat)} {mb a f : BlockId → Prop}
    (hro : ROExt m1 m2)
    (h23 : LocalEffect m2 m3 os os mr mb a f)
    (hf_m1 : ∀ b, f b → (m1.blocks b).isSome = true := by intro _ hf; cases hf) :
    LocalEffect m1 m3 os os mr mb a f := by
  rcases (LocalEffect.of_roExt (os := os) hro).trans h23 with ⟨hn, _, hp, hm, hfr, hal⟩
  refine ⟨hn, rfl, ?_, ?_, ?_, ?_⟩
  · intro b hs hnt hnm hnf
    exact hp b hs (fun ht => by rw [touchesBlock_append] at ht; exact ht.elim (touchesBlock_nil b) hnt)
      (by rintro (h | h | ⟨_, h⟩); exact False.elim h; exact hnm h; exact False.elim h)
      (by rintro (h | ⟨h, _⟩); exact False.elim h; exact hnf h)
  · intro b blk hb htm hnf
    obtain ⟨blk', hb', hmeta, hbytes⟩ := hm b blk hb
      (htm.imp (fun ht => touchesBlock_append.mpr (Or.inr ht)) (fun h => Or.inr (Or.inl h)))
      (by rintro (h | ⟨h, _⟩); exact False.elim h; exact hnf h)
    refine ⟨blk', hb', hmeta, fun hnm i hni => hbytes ?_ i ?_⟩
    · rintro (h | h | ⟨_, h⟩); exact False.elim h; exact hnm h; exact False.elim h
    · intro hi; rw [inMutRanges_append] at hi; exact hi.elim (inMutRanges_nil b i) hni
  · intro b hfb
    exact hfr b (Or.inr ⟨hfb, hf_m1 b hfb⟩)
  · intro b blk hn hs
    obtain ⟨hge, hlt, hor⟩ := hal b blk hn hs
    exact ⟨hge, hlt, hor.imp id fun ⟨ha, hk, hp'⟩ =>
      ⟨by rcases ha with ⟨h, _⟩ | h; exact False.elim h; exact h, hk, hp'⟩⟩

theorem _root_.VCGen.LocalEffect.step_alloc_heap {mInit m m' : Mem} {os : OSState}
    {mr : List (BlockId × Nat × Nat)} {mb a f : BlockId → Prop}
    {wb : BlockId} {wblk : Block}
    (heff : LocalEffect mInit m os os mr mb a f)
    (hwb_none : m.blocks wb = none)
    (hwb_ge : m.nextBlock ≤ wb)
    (hnext : m'.nextBlock = wb + 1)
    (hwb_some : m'.blocks wb = some wblk)
    (hwk : wblk.kind = .heap)
    (hwp : wblk.perm = .rw)
    (hoth : ∀ b, b ≠ wb → m'.blocks b = m.blocks b) :
    LocalEffect mInit m' os os mr mb (fun x => a x ∨ x = wb) f := by
  rcases heff with ⟨hn0, _, hp0, hm0, hfr0, hal0⟩
  refine ⟨by rw [hnext]; exact Nat.le_trans hn0 (Nat.le_trans hwb_ge (Nat.le_succ wb)),
    rfl, ?_, ?_, ?_, ?_⟩
  · intro b hs hnt hnm hnf
    have heq := hp0 b hs hnt hnm hnf
    have hne : b ≠ wb := fun h => by subst h; rw [hwb_none] at heq; simp [← heq] at hs
    exact (hoth b hne).trans heq
  · intro b blk hb htm hnf
    obtain ⟨blk', hb', hmeta, hbytes⟩ := hm0 b blk hb htm hnf
    have hne : b ≠ wb := fun h => by subst h; rw [hwb_none] at hb'; cases hb'
    exact ⟨blk', (hoth b hne).trans hb', hmeta, hbytes⟩
  · intro b hfb
    obtain ⟨blk, hb, hk, hnone⟩ := hfr0 b hfb
    have hne : b ≠ wb := fun h => by
      subst h
      exact absurd (Nat.lt_of_lt_of_le (lt_nextBlock_of_some hb) (Nat.le_trans hn0 hwb_ge)) (Nat.lt_irrefl _)
    exact ⟨blk, hb, hk, (hoth b hne).trans hnone⟩
  · intro b blk hn hs
    by_cases hbq : b = wb
    · rw [hbq, hwb_some] at hs; injection hs with hbeq; subst hbeq
      exact ⟨hbq ▸ Nat.le_trans hn0 hwb_ge, by rw [hbq, hnext]; exact Nat.lt_succ_self wb,
        Or.inr ⟨Or.inr hbq, hwk, hwp⟩⟩
    · rw [hoth b hbq] at hs
      obtain ⟨hge, hlt, hor⟩ := hal0 b blk hn hs
      exact ⟨hge, by rw [hnext]; exact Nat.lt_of_lt_of_le hlt (Nat.le_trans hwb_ge (Nat.le_succ wb)),
        hor.imp id fun ⟨ha, hk, hp'⟩ => ⟨Or.inl ha, hk, hp'⟩⟩

theorem _root_.VCGen.LocalEffect.trans_symHeap1_st {m m1 m2 : Mem} {os : OSState}
    {iw : InflateWitness} {alloc1 : BlockId → Prop} {lo hi : Nat}
    (heff1 : LocalEffect m m1 os os [] (fun b => b ∈ iw.ownedList) alloc1 (fun _ => False))
    (heff2 : LocalEffect m1 m2 os os [(iw.stBid, lo, hi)] (fun _ => False) (fun _ => False) (fun _ => False))
    (_hall_none : ∀ b, alloc1 b → (m.blocks b).isNone = true) :
    LocalEffect m m2 os os [] (fun b => b ∈ iw.ownedList) alloc1 (fun _ => False) := by
  rcases heff1.trans heff2 with ⟨hn, _, hp, hm, _, hal⟩
  refine ⟨hn, rfl, ?_, ?_, fun _ h => False.elim h, ?_⟩
  · intro b hs _ hnm _
    exact hp b hs
      (by
        rw [touchesBlock_append]; rintro (h | ⟨r, hr, hrb⟩)
        · exact touchesBlock_nil b h
        · simp only [List.mem_singleton] at hr; subst hr; dsimp only at hrb; subst hrb
          exact hnm (by simp [InflateWitness.ownedList]))
      (by
        rintro (h | h | ⟨hnone, _⟩)
        · exact hnm h
        · exact False.elim h
        · cases hmb : m.blocks b <;> simp [hmb] at hs hnone)
      (by rintro (h | ⟨h, _⟩) <;> exact False.elim h)
  · intro b blk hb htm _
    have hown : b ∈ iw.ownedList := htm.elim (fun h => False.elim (touchesBlock_nil b h)) id
    obtain ⟨blk', hb', hmeta, _⟩ := hm b blk hb (Or.inr (Or.inl hown))
      (by rintro (h | ⟨h, _⟩) <;> exact False.elim h)
    exact ⟨blk', hb', hmeta, fun hnm => False.elim (hnm hown)⟩
  · intro b blk hn hs
    obtain ⟨hge, hlt, hor⟩ := hal b blk hn hs
    exact ⟨hge, hlt, hor.imp id fun ⟨ha, hk, hp'⟩ =>
      ⟨by rcases ha with ⟨ha1, _⟩ | ha2; exact ha1; exact False.elim ha2, hk, hp'⟩⟩

end Zlib.Proof.InflateAux

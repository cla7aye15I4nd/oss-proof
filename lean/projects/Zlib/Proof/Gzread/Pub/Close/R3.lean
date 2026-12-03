import Zlib.Proof.Gzread.Pub.Close.R2

/-! # `gzclose_r`: `ZlibInv` with one `gzFile` fewer (`Zlib.Proof.GzreadPubCloseR3`) -/

namespace Zlib.Proof.GzreadPub
open C99 Machine C99.Sem C99.Proof VCGen Zlib.Spec Zlib.Gzread Zlib.Proof Zlib.Proof.GzlibCore
set_option maxRecDepth 200000

theorem gzrp_nodup_append_disj {α : Type _} {l₁ l₂ : List α}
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


theorem gzrp_nodup_append_of_disj {α : Type _} {l₁ l₂ : List α}
    (h1 : l₁.Nodup) (h2 : l₂.Nodup) (hd : ∀ x, x ∈ l₁ → x ∉ l₂) :
    (l₁ ++ l₂).Nodup := by
  induction l₁ with
  | nil => simpa using h2
  | cons a t ih =>
    rw [List.nodup_cons] at h1
    simp only [List.cons_append, List.nodup_cons, List.mem_append, not_or]
    exact ⟨⟨h1.1, hd a (.head _)⟩, ih h1.2 (fun x hx => hd x (.tail _ hx))⟩


theorem gzrp_stream_ne_errno {prog : Prog} {gEnv : Env} {m0 m : Mem} {os0 os : OSState}
    {v : ClientView} {owned : BlockSet} {p : (BlockId × Int64) × StreamWit}
    (hInv : ZlibInv prog gEnv m0 os0 v owned m os)
    (hp_inv : StreamStateInv prog.tags gEnv m p.1 p.2.kind p.2) : p.1.1 ≠ os.errnoBlk := by
  rcases p with ⟨⟨pb, poff⟩, pw⟩
  dsimp only at hp_inv ⊢
  intro heq; subst heq
  have hst_f := hp_inv.state_eq
  obtain ⟨eblk, heb, hesz, _, _, _⟩ := hInv.toBaseInv.errnoValid
  unfold readField? Sem.readVal Mem.readBytes at hst_f
  rw [hInv.2.1.prog_tags_eq, fieldLayout_z_stream_s_state] at hst_f
  have hbad : Mem.inBounds eblk (poff + 56) 8 = false := by
    unfold Mem.inBounds; rw [hesz]; simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega
  cases ha : Mem.isAligned eblk (poff + 56) 8 <;>
    simp [ha, CTy.unqual, heb, hbad, guard, bind, Option.bind] at hst_f


theorem gzrp_mem_flatMap_filter_ne {α β : Type _} [DecidableEq α]
    {f : α → List β} {l : List α} {p : α → Bool} {x : β}
    (h : x ∈ (l.filter p).flatMap f) : x ∈ l.flatMap f := by
  rw [List.mem_flatMap] at h ⊢
  rcases h with ⟨a, ha, hx⟩
  exact ⟨a, (List.mem_filter.mp ha).1, hx⟩


theorem gzrp_nodup_flatMap_filter {α β : Type _}
    {f : α → List β} {l : List α} (p : α → Bool)
    (h : (l.flatMap f).Nodup) : ((l.filter p).flatMap f).Nodup := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.flatMap_cons] at h
    obtain ⟨ha, ht, hdisj⟩ := gzrp_nodup_append_disj h
    simp only [List.filter_cons]
    cases hp : p a
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact ih ht
    · simp only [↓reduceIte, List.flatMap_cons]
      refine gzrp_nodup_append_of_disj ha (ih ht) (fun x hxa hxt => ?_)
      rw [List.mem_flatMap] at hxt
      rcases hxt with ⟨b, hb, hxb⟩
      exact hdisj x hxa (List.mem_flatMap.mpr ⟨b, (List.mem_filter.mp hb).1, hxb⟩)


theorem gzrp_gz_owned_disj {gzWits : List GzWitness} {gw0 : GzWitness}
    (hnd : (gzWits.flatMap GzWitness.ownedList).Nodup) (h0 : gw0 ∈ gzWits) :
    ∀ g ∈ gzWits, g ≠ gw0 → ∀ y ∈ g.ownedList, y ∉ gw0.ownedList := by
  intro g hg hne
  induction gzWits with
  | nil => cases hg
  | cons hd tl ih =>
    rw [List.flatMap_cons] at hnd
    obtain ⟨_, hnd_tl, hd_disj⟩ := gzrp_nodup_append_disj hnd
    rcases List.mem_cons.mp hg with rfl | hgt <;> rcases List.mem_cons.mp h0 with h0hd | h0tl
    · exact False.elim (hne h0hd.symm)
    · intro y hy hy0; exact hd_disj y hy (List.mem_flatMap.mpr ⟨gw0, h0tl, hy0⟩)
    · subst h0hd; intro y hy hy0; exact hd_disj y hy0 (List.mem_flatMap.mpr ⟨g, hgt, hy⟩)
    · exact ih hnd_tl h0tl hgt

/-- `ZlibInv` after a step that modifies only the blocks of one read-mode `gzFile` (and `errno`), frees
only its blocks, and leaves its state block dead: the view loses that `gzFile`. -/
theorem gzrp_zlibInv_remove_gz {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {v : ClientView} {owned : BlockSet} {m m' : Mem} {os os' : OSState}
    {mr : List (BlockId × Nat × Nat)} {mb al fr : BlockId → Prop} {gw : GzWitness}
    (hInv : ZlibInv prog gEnv m0 os0 v owned m os) (hhas : gw.gzBid ∈ v.gzFiles)
    (hgw : GzStateInv prog.tags gEnv m gw)
    (hmode : readIntField? prog.tags m (.ptr gw.gzBid 0) "gz_state" "mode" = some 7247)
    (heff : OSLocalEffect m m' os os' mr mb al fr)
    (hmod : ∀ b, (TouchesBlock mr b ∨ mb b) → b ∈ gw.ownedList ∨ b = os.errnoBlk)
    (hfr : ∀ b, fr b → b ∈ gw.ownedList)
    (hstr : os'.strerrorBlk = os.strerrorBlk) (hgone : ∀ b ∈ gw.ownedList, m'.blocks b = none)
    (hmodO : ∀ b, (TouchesBlock mr b ∨ mb b) → b ∈ gw.ownedList) :
    ∃ owned', (∀ b, owned' b → owned b) ∧
      (∀ b, owned b → m'.blocks b = none ∨ owned' b) ∧
      ZlibInv prog gEnv m0 os0 (v.closeGz (.ptr gw.gzBid 0) m') owned' m' os' := by
  obtain ⟨streamWits, gzWits, gw0, hms, hmg, hnd_v, hnd_all, hown, hst, hgz, hgw0_mem, hgw0_bid, hgw0_inv,
    hgw0_own, _⟩ := hInv.lookup_gz hhas
  have e : gw0 = gw := GzStateInvBase.gzr_witness_unique hgw0_inv hgw hgw0_bid (by rw [hgw0_bid]; exact hmode)
  subst e
  obtain ⟨hnd_sflat, hnd_gflat, hdisj_sg⟩ := gzrp_nodup_append_disj hnd_all
  let gzWits' := gzWits.filter (fun g => g.gzBid != gw0.gzBid)
  let owned' : BlockSet := fun b => b ∈ allOwnedList streamWits gzWits'
  have hv' : v.closeGz (.ptr gw0.gzBid 0) m' = { v with gzFiles := v.gzFiles.filter (· != gw0.gzBid) } := by
    simp [ClientView.closeGz, PtrBlock, hgone gw0.gzBid (by simp [GzWitness.ownedList])]
  have hmg' : gzWits'.map GzWitness.gzBid = (v.closeGz (.ptr gw0.gzBid 0) m').gzFiles := by
    rw [hv', ← hmg, List.filter_map]; rfl
  have hnd_gflat' : (gzWits'.flatMap GzWitness.ownedList).Nodup :=
    gzrp_nodup_flatMap_filter (fun g => g.gzBid != gw0.gzBid) hnd_gflat
  have hnd_all' : (allOwnedList streamWits gzWits').Nodup :=
    gzrp_nodup_append_of_disj hnd_sflat hnd_gflat'
      (fun x hx1 hx2 => hdisj_sg x hx1 (gzrp_mem_flatMap_filter_ne hx2))
  have hown'_sub : ∀ b, owned' b → owned b := by
    intro b hb
    apply (hown b).mpr
    simp only [owned', allOwnedList, List.mem_append] at hb ⊢
    exact hb.imp id gzrp_mem_flatMap_filter_ne
  have hgw_own : ∀ b ∈ gw0.ownedList, owned b := hgw0_own
  have hm0_ok : ∀ b, (m0.blocks b).isSome = true → b ≠ os0.errnoBlk →
      ¬ TouchesBlock mr b ∧ ¬ mb b ∧ ¬ fr b ∧ (os.strerrorBlk = some b → os'.strerrorBlk = os.strerrorBlk) := by
    intro b hm0b hne
    have hno : b ∉ gw0.ownedList := fun hm => by
      have := (hInv.owned_heap_not_m0 (hgw_own b hm)).2.1
      cases h0 : m0.blocks b <;> simp [h0] at this hm0b
    have hne' : b ≠ os.errnoBlk := by rw [hInv.toBaseInv.errnoBlkEq]; exact hne
    refine ⟨fun ht => ?_, fun hm => ?_, fun hf => hno (hfr b hf), fun _ => hstr⟩
    · rcases hmod b (Or.inl ht) with h | h
      · exact hno h
      · exact hne' h
    · rcases hmod b (Or.inr hm) with h | h
      · exact hno h
      · exact hne' h
  have hroG : ∀ b blk, m.blocks b = some blk → blk.kind = .global → blk.perm = .ro →
      m'.blocks b = m.blocks b := by
    intro b blk hbm hgl hro
    have hno : b ∉ gw0.ownedList := fun hm => by
      obtain ⟨_, hhb, hhk, _⟩ := (hInv.owned_heap_not_m0 (hgw_own b hm)).1
      rw [hbm] at hhb; cases hhb; rw [hgl] at hhk; cases hhk
    have hne' : b ≠ os.errnoBlk := fun he => by
      obtain ⟨eblk, heb, _, _, hep, _⟩ := hInv.toBaseInv.errnoValid
      rw [← he, hbm] at heb; cases heb; rw [hro] at hep; cases hep
    have hnt : ¬ TouchesBlock mr b := fun ht => (hmod b (Or.inl ht)).elim hno hne'
    have hnm : ¬ mb b := fun hm => (hmod b (Or.inr hm)).elim hno hne'
    exact OSLocalEffect.blocks_eq_of_isSome heff (by simp [hbm]) hnt hnm (fun hf => hno (hfr b hf)) hne'
      (fun _ => hstr)
  have hsw_old : ∀ p ∈ streamWits, StreamStateInv prog.tags gEnv m p.1 p.2.kind p.2 ∧ p.1.1 ∉ p.2.ownedList :=
    fun p hp => ⟨(hst p hp).1, fun hm => (hst p hp).2.1 ((hown p.1.1).mpr (mem_allOwnedList_of_stream hp hm))⟩
  have hunt : ∀ y, owned y → y ∉ gw0.ownedList → y ≠ os.errnoBlk →
      ¬ TouchesBlock mr y ∧ ¬ mb y ∧ ¬ fr y ∧ y ≠ os.errnoBlk ∧
        (os.strerrorBlk = some y → os'.strerrorBlk = os.strerrorBlk) := fun y _ hno hne =>
    ⟨fun ht => (hmod y (Or.inl ht)).elim hno hne, fun hm => (hmod y (Or.inr hm)).elim hno hne,
      fun hf => hno (hfr y hf), hne, fun _ => hstr⟩
  have hown_ne_err : ∀ y, owned y → y ≠ os.errnoBlk := fun y hy he =>
    (hInv.owned_heap_not_m0 hy).2.2 (he.trans hInv.toBaseInv.errnoBlkEq)
  have ⟨⟨hunt_sw, hunt_gz⟩, hunt_gzb⟩ := LocalEffect_to_ZlibInv_untouched_others'
    (owned' := owned') heff hsw_old hgz hroG
    (fun _ => True) (fun g => g.gzBid ≠ gw0.gzBid)
    (fun p hp _ => by
      obtain ⟨hp_inv, hp_not_own, hp_not_win⟩ := hst p hp
      have hp_ne_err : p.1.1 ≠ os.errnoBlk := gzrp_stream_ne_errno hInv hp_inv
      have hp_no : p.1.1 ∉ gw0.ownedList := fun hm => hp_not_own (hgw_own _ hm)
      refine ⟨⟨fun ht => (hmod _ (Or.inl ht)).elim hp_no hp_ne_err, fun hm => (hmod _ (Or.inr hm)).elim hp_no hp_ne_err,
          fun hf => hp_no (hfr _ hf), hp_ne_err, fun _ => hstr⟩,
        fun y hy => ?_, fun ibw heq => ⟨fun hf => hp_not_win ibw heq (hgw_own _ (hfr _ hf)), fun _ => hstr,
          fun ho' => hp_not_win ibw heq (hown'_sub _ ho')⟩,
        fun ho' => hp_not_own (hown'_sub _ ho')⟩
      have hyo : owned y := (hown y).mpr (mem_allOwnedList_of_stream hp hy)
      exact hunt y hyo (fun hy0 => hdisj_sg y (List.mem_flatMap.mpr ⟨p, hp, hy⟩)
        (List.mem_flatMap.mpr ⟨gw0, hgw0_mem, hy0⟩)) (hown_ne_err y hyo))
    (fun g hg hne y hy => by
      have hyo : owned y := (hown y).mpr (mem_allOwnedList_of_gz hg hy)
      exact hunt y hyo (gzrp_gz_owned_disj hnd_gflat hgw0_mem g hg (fun he => hne (he ▸ rfl)) y hy)
        (hown_ne_err y hyo))
  have hsw_inv' : ∀ p ∈ streamWits,
      StreamStateInv prog.tags gEnv m' p.1 p.2.kind p.2 ∧ ¬ owned' p.1.1 ∧
      (∀ ibw, p.2 = .inflateBack ibw → ¬ owned' ibw.winBid) := fun p hp => hunt_sw p hp trivial
  have hpg : ∀ g ∈ gzWits', g ∈ gzWits ∧ g.gzBid ≠ gw0.gzBid := fun g hg => by
    obtain ⟨hm, hne⟩ := List.mem_filter.mp hg
    exact ⟨hm, by simpa [bne_iff_ne] using hne⟩
  have hown_ne_err' : os.errnoBlk ∈ gw0.ownedList → False := fun h =>
    (hInv.owned_heap_not_m0 (hgw_own _ h)).2.2 hInv.toBaseInv.errnoBlkEq
  have retained : ∀ b, owned b → m'.blocks b = none ∨ owned' b :=
    fun b hb => owned_after_remove_gz hgz hgw0_inv hgone ((hown b).mp hb)
  refine ⟨owned', hown'_sub, retained, OSLocalEffect_to_ZlibInv hInv heff hm0_ok streamWits gzWits'
    (by rw [hms, hv']) hmg' (by rw [hv']; exact hnd_v) hnd_all' (fun _ => Iff.rfl) hsw_inv'
    (fun g hg => hunt_gz g (hpg g hg).1 (hpg g hg).2)
    (fun g hg => hInv.gzSafe_of_blocks hmg (hpg g hg).1
      (hunt_gzb g (hpg g hg).1 (hpg g hg).2 _ (by simp [GzWitness.ownedList])) hstr)
    (fun g hg => hInv.gzRest_of_blocks hmg (hpg g hg).1
      (hunt_gzb g (hpg g hg).1 (hpg g hg).2 _ (by simp [GzWitness.ownedList])))
    (noNewStreams (by rw [hv']; exact fun _ h => h))
    (Or.inl ⟨fun ht => hown_ne_err' (hmodO _ (Or.inl ht)), fun hm => hown_ne_err' (hmodO _ (Or.inr hm))⟩)⟩

end Zlib.Proof.GzreadPub

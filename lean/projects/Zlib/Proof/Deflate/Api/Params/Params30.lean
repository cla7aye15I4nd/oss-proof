import Zlib.Proof.Deflate.Api.Params.Params29

/-!
# `deflateParams`: `ZlibInv` after the call (`Zlib.Proof.DeflateApiParams30`)

`dap_zlibInv`: `ZlibInv` survives a change of the stream's `z_stream` block, its owned blocks, and a client
block `NB` (the `next_out` buffer) that is not owned and not the cell of a live stream (P9).
-/

namespace Zlib.Proof.DeflateApiParams

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate Zlib.Proof

private theorem dap_nodup_append_disj {α : Type _} {l₁ l₂ : List α}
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

private theorem dap_eq_of_nodup_map_fst {α β : Type _} {l : List (α × β)}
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

private theorem dap_flat_disj {streamWits : List (BlockId × StreamWit)} {q p : BlockId × StreamWit}
    (hnd_sflat : (streamWits.flatMap (fun p => p.2.ownedList)).Nodup)
    (hq : q ∈ streamWits) (hp : p ∈ streamWits) (hne : p ≠ q) :
    ∀ y ∈ p.2.ownedList, y ∉ q.2.ownedList := by
  induction streamWits with
  | nil => cases hp
  | cons hd tl ih =>
    rw [List.flatMap_cons] at hnd_sflat
    obtain ⟨_, hnd_tl, hd_disj⟩ := dap_nodup_append_disj hnd_sflat
    rcases List.mem_cons.mp hp with rfl | hpt <;> rcases List.mem_cons.mp hq with h0hd | h0tl
    · exact False.elim (hne h0hd.symm)
    · intro y hy hyq; exact hd_disj y hy (List.mem_flatMap.mpr ⟨q, h0tl, hyq⟩)
    · subst h0hd; intro y hy hyq; exact hd_disj y hyq (List.mem_flatMap.mpr ⟨p, hpt, hy⟩)
    · exact ih hnd_tl h0tl hpt

private theorem dap_stream_ne_errno' {prog : Prog} {gEnv : Env} {m0 m : Mem} {os0 os : OSState}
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


theorem dap_zlibInv {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {v : ClientView} {owned : BlockSet} {m m' : Mem} {os : OSState}
    {sb : BlockId} {dw : DeflateWitness} {mr : List (BlockId × Nat × Nat)} {mb NB : BlockId → Prop}
    (hInv : ZlibInv prog gEnv m0 os0 v owned m os)
    (hhas : (sb, .deflate) ∈ v.streams)
    (hdw : DeflateStateInv prog.tags gEnv m (.ptr sb 0) dw)
    (hdw' : DeflateStateInv prog.tags gEnv m' (.ptr sb 0) dw)
    (hdt' : (∃ dt, readIntField? prog.tags m' (.ptr sb 0) "z_stream_s" "data_type" = some dt) ∧
      DeflateRestSlack prog.tags m' dw)
    (hsb_tc : TypedCell prog.tags m (.ptr sb 0) (.structTy "z_stream_s"))
    (heff : LocalEffect m m' os os mr mb (fun _ => False) (fun _ => False))
    (hfoot : ∀ b, (TouchesBlock mr b ∨ mb b) → b = sb ∨ b ∈ dw.ownedList ∨ NB b)
    (hNB : ∀ b, NB b → ¬ owned b ∧ (∀ p ∈ v.streams, p.1 ≠ b) ∧ ∃ blk, m.blocks b = some blk ∧ blk.perm = .rw)
    (hErr : ErrnoReadable m' os) :
    ZlibInv prog gEnv m0 os0 v owned m' os := by
  obtain ⟨streamWits, gzWits, sw0, hms, hmg, hnd_v, hnd_all, hown, hst, hgz,
    hsw0_mem, hsw0_kind, hsw0_inv, hsb_not_own, hsw0_own, hsw0_fresh⟩ := hInv.lookup_stream hhas
  have hnd_sw_fst : (streamWits.map Prod.fst).Nodup := by
    have heq : streamWits.map Prod.fst = v.streams.map Prod.fst := by rw [← hms, List.map_map]; rfl
    rw [heq]; exact hnd_v
  obtain ⟨hnd_sflat, _, hdisj_sg⟩ := dap_nodup_append_disj hnd_all
  have hsw0_eq : sw0 = .deflate dw := by
    cases sw0 with
    | inflate _ | inflateBack _ => cases hsw0_kind
    | deflate dw0 =>
      have hdw0 : DeflateStateInv prog.tags gEnv m (.ptr sb 0) dw0 := hsw0_inv.1
      rw [deflateStateInv_unique_de hdw0 hdw]
  subst hsw0_eq
  rcases hsb_tc with ⟨_, _, sblk0, hpeq0, hsblk0, hsperm0, _, _⟩
  cases hpeq0
  have hown_dw : ∀ b ∈ dw.ownedList, owned b := fun b hb => hsw0_own b (by simpa [StreamWit.ownedList] using hb)
  -- untouched: a block that is not `sb`, not owned by this stream and not in `NB`
  have hun : ∀ b, b ≠ sb → b ∉ dw.ownedList → ¬ NB b → ¬ TouchesBlock mr b ∧ ¬ mb b := by
    intro b h1 h2 h3
    exact ⟨fun ht => by rcases hfoot b (Or.inl ht) with e | e | e <;> contradiction,
      fun hm => by rcases hfoot b (Or.inr hm) with e | e | e <;> contradiction⟩
  have hm0_ok : ∀ b, (m0.blocks b).isSome = true → b ≠ os0.errnoBlk →
      ¬ TouchesBlock mr b ∧ ¬ mb b ∧ ¬ False := by
    intro b hm0b hne
    have hb1 : b ≠ sb := hInv.m0_blocks_disjoint_of_writable hsblk0 hsperm0 b hm0b hne
    have hb2 : b ∉ dw.ownedList := fun hb => by
      have hf := (hsw0_fresh b (by simpa [StreamWit.ownedList] using hb)).1
      cases h0 : m0.blocks b <;> simp [h0] at hm0b hf
    have hb3 : ¬ NB b := fun hb => by
      obtain ⟨_, _, blk, hbm, hrw⟩ := hNB b hb
      exact hInv.m0_blocks_disjoint_of_writable hbm hrw b hm0b hne rfl
    exact ⟨(hun b hb1 hb2 hb3).1, (hun b hb1 hb2 hb3).2, id⟩
  have hroG : ∀ b blk, m.blocks b = some blk → blk.kind = .global → blk.perm = .ro →
      m'.blocks b = m.blocks b := by
    intro b blk hbm hgl hro
    have hnm : ¬ b ∈ dw.ownedList := by
      intro hb
      obtain ⟨_, hhb, hhk, _⟩ := DeflateStateInv.owned_heap hdw b hb
      rw [hbm] at hhb; cases hhb; rw [hgl] at hhk; cases hhk
    have hne_sb : b ≠ sb := fun heq => by subst heq; rw [hsblk0] at hbm; cases hbm; rw [hsperm0] at hro; cases hro
    have hnb : ¬ NB b := fun hb => by
      obtain ⟨_, _, blk', hbm', hrw⟩ := hNB b hb
      rw [hbm] at hbm'; cases hbm'; rw [hrw] at hro; cases hro
    obtain ⟨h1, h2⟩ := hun b hne_sb hnm hnb
    exact heff.2.2.1 b (by simp [hbm]) h1 h2 id
  have hsw_inv' : ∀ p ∈ streamWits,
      StreamStateInv prog.tags gEnv m' p.1 p.2.kind p.2 ∧ ¬ owned p.1 ∧
      (∀ ibw, p.2 = .inflateBack ibw → ¬ owned ibw.winBid) := by
    intro p hp
    obtain ⟨hp_inv, hp_not_own, hp_not_win⟩ := hst p hp
    by_cases hpsb : p.1 = sb
    · have hpeq := dap_eq_of_nodup_map_fst hnd_sw_fst hp hsw0_mem hpsb
      subst hpeq
      exact ⟨⟨hdw', hdt'⟩, hp_not_own, fun _ h => by cases h⟩
    · have hp_ne_err : p.1 ≠ os.errnoBlk := dap_stream_ne_errno' hInv hp_inv
      have hne_pq : p ≠ (sb, .deflate dw) := fun heq => hpsb (by rw [heq])
      have hdisj_p := dap_flat_disj hnd_sflat hsw0_mem hp hne_pq
      have hp_v : (p.1, p.2.kind) ∈ v.streams := by rw [← hms]; exact List.mem_map_of_mem hp
      have hp1nb : ¬ NB p.1 := fun hb => (hNB p.1 hb).2.1 _ hp_v rfl
      have hp1 := hun p.1 hpsb (fun hm => hp_not_own (hown_dw _ hm)) hp1nb
      refine ⟨LocalEffect_to_ZlibInv_untouched_stream (LocalEffect.to_osLocalEffect heff)
        hp_inv (fun hm => hp_not_own ((hown p.1).mpr (mem_allOwnedList_of_stream hp hm)))
        ⟨hp1.1, hp1.2, id, hp_ne_err, fun _ => rfl⟩
        (fun y hy => by
          have hyo : owned y := (hown y).mpr (mem_allOwnedList_of_stream hp hy)
          have hy1 := hun y (fun heq => hsb_not_own (heq ▸ hyo))
            (fun hm => hdisj_p y hy (by simpa [StreamWit.ownedList] using hm)) (fun hb => (hNB y hb).1 hyo)
          exact ⟨hy1.1, hy1.2, id,
            fun heq => (hInv.owned_heap_not_m0 hyo).2.2 (heq.trans hInv.toBaseInv.errnoBlkEq), fun _ => rfl⟩)
        hroG (fun _ _ => ⟨id, fun _ => rfl⟩), hp_not_own, hp_not_win⟩
  have hgz_un : ∀ gw ∈ gzWits, ∀ y ∈ gw.ownedList, ¬ TouchesBlock mr y ∧ ¬ mb y := by
    intro gw hgw y hy
    have hyo : owned y := (hown y).mpr (mem_allOwnedList_of_gz hgw hy)
    exact hun y (fun heq => hsb_not_own (heq ▸ hyo))
      (fun hm => hdisj_sg y
        (List.mem_flatMap.mpr ⟨(sb, .deflate dw), hsw0_mem, by simpa [StreamWit.ownedList] using hm⟩)
        (List.mem_flatMap.mpr ⟨gw, hgw, hy⟩)) (fun hb => (hNB y hb).1 hyo)
  have hgz_inv' : ∀ gw ∈ gzWits, GzStateInv prog.tags gEnv m' gw := fun gw hgw =>
    LocalEffect_to_ZlibInv_untouched_gz (LocalEffect.to_osLocalEffect heff) (hgz gw hgw)
      (fun y hy => ⟨(hgz_un gw hgw y hy).1, (hgz_un gw hgw y hy).2, id,
        fun heq => (hInv.owned_heap_not_m0 ((hown y).mpr (mem_allOwnedList_of_gz hgw hy))).2.2
          (heq.trans hInv.toBaseInv.errnoBlkEq),
        fun _ => rfl⟩) hroG
  exact LocalEffect_to_ZlibInv hInv heff hm0_ok streamWits gzWits hms hmg hnd_v hnd_all hown hsw_inv' hgz_inv'
    (fun gw hgw => hInv.gzSafe_of_blocks hmg hgw
      (by
        obtain ⟨b, hb, _⟩ := (hgz gw hgw).owned_heap gw.gzBid (by simp [GzWitness.ownedList])
        have h1 := hgz_un gw hgw gw.gzBid (by simp [GzWitness.ownedList])
        exact heff.2.2.1 gw.gzBid (by simp [hb]) h1.1 h1.2 id) rfl)
    (fun gw hgw => hInv.gzRest_of_blocks hmg hgw
      (by
        obtain ⟨b, hb, _⟩ := (hgz gw hgw).owned_heap gw.gzBid (by simp [GzWitness.ownedList])
        have h1 := hgz_un gw hgw gw.gzBid (by simp [GzWitness.ownedList])
        exact heff.2.2.1 gw.gzBid (by simp [hb]) h1.1 h1.2 id))
    (noNewStreams (fun _ h => h)) (Or.inr hErr)

end Zlib.Proof.DeflateApiParams

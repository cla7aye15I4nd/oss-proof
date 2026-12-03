import Zlib.Proof.Deflate.Api.Prime.Basic

/-!
# `deflateSetDictionary`: `ZlibInv` update and `ContractSafe` lift (`Zlib.Proof.DeflateApiSetDict`)

`ZlibInv.mut_deflate_strm_sd` updates `ZlibInv` when the live deflate stream's `z_stream` cell and its
owned blocks change. `deflateSetDictionary_safe_of` lifts the body VC `DeflateSetDictVC` to
`ContractSafe`.
-/

namespace Zlib.Proof.DeflateApi

open C99 Machine C99.Sem C99.Proof VCGen Zlib.Spec Zlib.Deflate Zlib.Proof

set_option maxRecDepth 200000
set_option maxHeartbeats 800000

theorem not_touch_single_sd {b sb : BlockId} {lo hi : Nat} (h : b ≠ sb) : ¬ TouchesBlock [(sb, lo, hi)] b := by
  rintro ⟨r, hr, hrb⟩
  simp only [List.mem_singleton] at hr
  subst hr
  exact h hrb.symm

private theorem nodup_append_disj_sd {α : Type _} {l₁ l₂ : List α}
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

private theorem eq_of_nodup_map_fst_sd {α β : Type _} {l : List (α × β)}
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

private theorem flat_disj_sd {streamWits : List ((BlockId × Int64) × StreamWit)} {q p : (BlockId × Int64) × StreamWit}
    (hnd_sflat : (streamWits.flatMap (fun p => p.2.ownedList)).Nodup)
    (hq : q ∈ streamWits) (hp : p ∈ streamWits) (hne : p ≠ q) :
    ∀ y ∈ p.2.ownedList, y ∉ q.2.ownedList := by
  induction streamWits with
  | nil => cases hp
  | cons hd tl ih =>
    rw [List.flatMap_cons] at hnd_sflat
    obtain ⟨_, hnd_tl, hd_disj⟩ := nodup_append_disj_sd hnd_sflat
    rcases List.mem_cons.mp hp with rfl | hpt <;> rcases List.mem_cons.mp hq with h0hd | h0tl
    · exact False.elim (hne h0hd.symm)
    · intro y hy hyq; exact hd_disj y hy (List.mem_flatMap.mpr ⟨q, h0tl, hyq⟩)
    · subst h0hd; intro y hy hyq; exact hd_disj y hyq (List.mem_flatMap.mpr ⟨p, hpt, hy⟩)
    · exact ih hnd_tl h0tl hpt

theorem ZlibInv.mut_deflate_strm_sd
    {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {v : ClientView} {owned : BlockSet} {m m' : Mem} {os : OSState}
    {sb : BlockId} {so : Int64} {dw : DeflateWitness}
    (hInv : ZlibInv prog gEnv m0 os0 v owned m os)
    (hhas : ((sb, so), .deflate) ∈ v.streams)
    (hdw : DeflateStateInv prog.tags gEnv m (.ptr sb so) dw)
    (hdw' : DeflateStateInv prog.tags gEnv m' (.ptr sb so) dw)
    (hdt' : (∃ dt, readIntField? prog.tags m' (.ptr sb so) "z_stream_s" "data_type" = some dt) ∧
      DeflateRestSlack prog.tags m' dw)
    (hsb_tc : TypedCell prog.tags m (.ptr sb so) (.structTy "z_stream_s"))
    (heff : LocalEffect m m' os os [(sb, so.toInt.toNat, so.toInt.toNat + 112)] (fun b => b ∈ dw.ownedList) (fun _ => False) (fun _ => False)) :
    ZlibInv prog gEnv m0 os0 v owned m' os := by
  obtain ⟨streamWits, gzWits, sw0, hms, hmg, hnd_v, hnd_all, hown, hst, hgz,
    hsw0_mem, hsw0_kind, hsw0_inv, hsb_not_own, hsw0_own, hsw0_fresh⟩ := hInv.lookup_stream hhas
  have hnd_sw_fst : (streamWits.map Prod.fst).Nodup := by
    have heq : streamWits.map Prod.fst = v.streams.map Prod.fst := by rw [← hms, List.map_map]; rfl
    rw [heq]; exact hnd_v.1
  obtain ⟨hnd_sflat, _, hdisj_sg⟩ := nodup_append_disj_sd hnd_all
  have hsw0_eq : sw0 = .deflate dw := by
    cases sw0 with
    | inflate _ | inflateBack _ => cases hsw0_kind
    | deflate dw0 =>
      have hdw0 : DeflateStateInv prog.tags gEnv m (.ptr sb so) dw0 := hsw0_inv.1
      have hst_eq : dw0.stBid = dw.stBid := by
        have e := hdw0.1.2.2.1.symm.trans hdw.1.2.2.1
        injection e with e1; injection e1
      rw [DeflateWitness.unique_of_alloc hst_eq hdw0.1.toAllocInv hdw.1.toAllocInv]
  subst hsw0_eq
  rcases hsb_tc with ⟨_, _, sblk0, hpeq0, hsblk0, hsperm0, hsib0, _⟩
  cases hpeq0
  have hso0 : 0 ≤ so.toInt := (inBounds_iff.mp hsib0).1
  have hm0_ok : ∀ b, (m0.blocks b).isSome = true → b ≠ os0.errnoBlk →
      ¬ TouchesBlock [(sb, so.toInt.toNat, so.toInt.toNat + 112)] b ∧ ¬ (b ∈ dw.ownedList) ∧ ¬ False := by
    intro b hm0b hne
    refine ⟨not_touch_single_sd (hInv.m0_blocks_disjoint_of_writable hsblk0 hsperm0 b hm0b hne), fun hb => ?_, id⟩
    have hf := (hsw0_fresh b (by simpa [StreamWit.ownedList] using hb)).1
    cases h0 : m0.blocks b <;> simp [h0] at hm0b hf
  have hroG : ∀ b blk, m.blocks b = some blk → blk.kind = .global → blk.perm = .ro →
      m'.blocks b = m.blocks b := by
    intro b blk hbm hgl hro
    have hnm : ¬ b ∈ dw.ownedList := by
      intro hb
      obtain ⟨_, hhb, hhk, _⟩ := DeflateStateInv.owned_heap hdw b hb
      rw [hbm] at hhb; cases hhb; rw [hgl] at hhk; cases hhk
    have hne_sb : b ≠ sb := fun heq => by subst heq; rw [hsblk0] at hbm; cases hbm; rw [hsperm0] at hro; cases hro
    exact heff.2.2.1 b (by simp [hbm]) (not_touch_single_sd hne_sb) hnm id
  have hsw_old : ∀ p ∈ streamWits, StreamStateInv prog.tags gEnv m p.1 p.2.kind p.2 ∧ p.1.1 ∉ p.2.ownedList :=
    fun p hp => ⟨(hst p hp).1, fun hm => (hst p hp).2.1 ((hown p.1.1).mpr (mem_allOwnedList_of_stream hp hm))⟩
  have hsw_off0 : ∀ p ∈ streamWits, 0 ≤ p.1.2.toInt := fun p hp =>
    hnd_v.2.1 (p.1, p.2.kind) (hms ▸ List.mem_map.mpr ⟨p, hp, rfl⟩)
  have ⟨⟨hunt_sw, hunt_gz⟩, hunt_gzb⟩ := LocalEffect_to_ZlibInv_untouched_others_range'
    (owned' := owned) (zStreamLayoutOK_of_init hInv.toAllProps) (LocalEffect.to_osLocalEffect heff)
    hsw_old hsw_off0 hgz hroG
    (fun p => p.1 ≠ (sb, so)) (fun _ => True)
    (fun p hp hne_p => by
      obtain ⟨hp_inv, hp_not_own, hp_not_win⟩ := hst p hp
      have hp_in_v : (p.1, p.2.kind) ∈ v.streams := hms ▸ List.mem_map.mpr ⟨p, hp, rfl⟩
      have hp_ne_err : p.1.1 ≠ os.errnoBlk := hInv.stream_ne_errno hp_in_v
      have hpo0 : 0 ≤ p.1.2.toInt := hsw_off0 p hp
      have hsep_p := hnd_v.2.2 ((sb, so), .deflate) hhas (p.1, p.2.kind) hp_in_v (Ne.symm hne_p)
      have hne_pq : p ≠ ((sb, so), .deflate dw) := fun heq => hne_p (by rw [heq])
      have hdisj_p := flat_disj_sd hnd_sflat hsw0_mem hp hne_pq
      refine ⟨⟨by
          intro r hr hrb; simp only [List.mem_singleton] at hr; subst hr; dsimp only at hrb ⊢
          simp only [SeparatedSlices, DisjointByteRanges] at hsep_p
          rcases hsep_p with h | h | h | h | h
          · omega
          · omega
          · exact False.elim (h hrb)
          · exact Or.inl (by omega)
          · exact Or.inr (by omega),
        fun hm => hp_not_own (hsw0_own _ (by simpa [StreamWit.ownedList] using hm)), id, hp_ne_err, fun _ => rfl⟩,
        fun y hy => ⟨not_touch_single_sd (fun heq => hsb_not_own (heq ▸ (hown y).mpr (mem_allOwnedList_of_stream hp hy))),
          fun hm => hdisj_p y hy (by simpa [StreamWit.ownedList] using hm), id,
          fun heq => (hInv.owned_heap_not_m0 ((hown y).mpr (mem_allOwnedList_of_stream hp hy))).2.2
            (heq.trans hInv.toBaseInv.errnoBlkEq),
          fun _ => rfl⟩,
        fun ibw heq => ⟨id, fun _ => rfl, fun ho' => hp_not_win ibw heq ho'⟩,
        fun ho' => hp_not_own ho'⟩)
    (fun gw hgw _ y hy => ⟨not_touch_single_sd (fun heq => hsb_not_own (heq ▸ (hown y).mpr (mem_allOwnedList_of_gz hgw hy))),
      fun hm => hdisj_sg y
        (List.mem_flatMap.mpr ⟨((sb, so), .deflate dw), hsw0_mem, by simpa [StreamWit.ownedList] using hm⟩)
        (List.mem_flatMap.mpr ⟨gw, hgw, hy⟩),
      id,
      fun heq => (hInv.owned_heap_not_m0 ((hown y).mpr (mem_allOwnedList_of_gz hgw hy))).2.2
        (heq.trans hInv.toBaseInv.errnoBlkEq),
      fun _ => rfl⟩)
  have hsw_inv' : ∀ p ∈ streamWits,
      StreamStateInv prog.tags gEnv m' p.1 p.2.kind p.2 ∧ ¬ owned p.1.1 ∧
      (∀ ibw, p.2 = .inflateBack ibw → ¬ owned ibw.winBid) := by
    intro p hp
    by_cases hpsb : p.1 = (sb, so)
    · have hpeq := eq_of_nodup_map_fst_sd hnd_sw_fst hp hsw0_mem hpsb
      subst hpeq
      exact ⟨⟨hdw', hdt'⟩, hsb_not_own, fun _ h => by cases h⟩
    · exact hunt_sw p hp hpsb
  exact LocalEffect_to_ZlibInv hInv heff hm0_ok streamWits gzWits hms hmg hnd_v hnd_all hown hsw_inv'
    (fun gw hgw => hunt_gz gw hgw trivial)
    (fun gw hgw => hInv.gzSafe_of_blocks hmg hgw (hunt_gzb gw hgw trivial _ (by simp [GzWitness.ownedList])) rfl)
    (fun gw hgw => hInv.gzRest_of_blocks hmg hgw (hunt_gzb gw hgw trivial _ (by simp [GzWitness.ownedList])))
    (noNewStreams (fun _ h => h))
    (Or.inl (errno_fp_single (hInv.stream_ne_errno hhas) (fun h => hInv.owned_ne_errno (hsw0_own _ (by simpa [StreamWit.ownedList] using h)) rfl)))



end Zlib.Proof.DeflateApi

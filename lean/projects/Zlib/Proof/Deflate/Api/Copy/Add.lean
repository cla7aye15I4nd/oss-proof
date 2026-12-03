import Zlib.Proof.Deflate.Api.Prime.Basic
import Zlib.Proof.Inflate.Auxiliary

/-!
# `deflateCopy` segment: `ZlibInv` registration of the copied stream (`Zlib.Proof.DeflateApiCopyAdd`)

`ZlibInv.add_deflate_stream_local` is the deflate analogue of `ZlibInv.add_inflate_stream`
(local version; the init agent's `DeflateInit*` version is not importable yet).
-/

namespace Zlib.Proof.DeflateApi

open C99 Machine C99.Sem C99.Proof VCGen Zlib.Spec Zlib.Proof

set_option maxRecDepth 200000
set_option maxHeartbeats 800000

private theorem nodup_append_of_disj_ca {α : Type _} {l₁ l₂ : List α}
    (h1 : l₁.Nodup) (h2 : l₂.Nodup) (hd : ∀ x, x ∈ l₁ → x ∉ l₂) :
    (l₁ ++ l₂).Nodup := by
  induction l₁ with
  | nil => simpa using h2
  | cons a t ih =>
    rw [List.nodup_cons] at h1
    simp only [List.cons_append, List.nodup_cons, List.mem_append, not_or]
    exact ⟨⟨h1.1, hd a (.head _)⟩, ih h1.2 (fun x hx => hd x (.tail _ hx))⟩

theorem ZlibInv.add_deflate_stream_local
    {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {v : ClientView} {owned : BlockSet} {m m' : Mem} {os : OSState}
    {sb : BlockId} {so : Int64} {iw : DeflateWitness}
    (hInv : ZlibInv prog gEnv m0 os0 v owned m os)
    (hsep : ∀ key k, (key, k) ∈ v.streams → SeparatedSlices (.ptr sb so) 112 (.ptr key.1 key.2) 112)
    (hsb_tc : TypedCell prog.tags m (.ptr sb so) (.structTy "z_stream_s"))
    (hsb_not_own : ¬ owned sb)
    (hiw_inv : DeflateStateInv prog.tags gEnv m' (.ptr sb so) iw)
    (hdt : (∃ dt, readIntField? prog.tags m' (.ptr sb so) "z_stream_s" "data_type" = some dt) ∧
      DeflateRestSlack prog.tags m' iw)
    (hiw_fresh : ∀ b ∈ iw.ownedList, (m.blocks b).isNone = true ∧ (m0.blocks b).isNone = true ∧
      b ≠ os0.errnoBlk ∧ b ≠ sb)
    (heff : LocalEffect m m' os os [(sb, so.toInt.toNat, so.toInt.toNat + 112)] (fun _ => False) (fun b => b ∈ iw.ownedList) (fun _ => False)) :
    ∃ owned',
      (∀ b, owned' b ↔ owned b ∨ b ∈ iw.ownedList) ∧
      OwnershipStep m m' owned owned' ∧
      ZlibInv prog gEnv m0 os0 (v.addStream (.ptr sb so) .deflate) owned' m' os := by
  rcases hInv with ⟨hBase, hAll, hNonErr, hErrmsg, streamWits, gzWits, hms, hmg, hnd_v, hnd_all, hown, hst, hgz, hstr⟩
  have hInv : ZlibInv prog gEnv m0 os0 v owned m os :=
    ⟨hBase, hAll, hNonErr, hErrmsg, streamWits, gzWits, hms, hmg, hnd_v, hnd_all, hown, hst, hgz, hstr⟩
  let streamWits' := ((sb, so), .deflate iw) :: streamWits
  let v' := v.addStream (.ptr sb so) .deflate
  let owned' : BlockSet := fun b => b ∈ allOwnedList streamWits' gzWits
  have hms' : streamWits'.map (fun p => (p.1, p.2.kind)) = v'.streams := by
    simp only [streamWits', v', ClientView.addStream, List.map_cons, hms]; rfl
  have hsb_ne_err := hInv.ne_errno_of_zstream hsb_tc
  rcases hsb_tc with ⟨_, _, sblk0, hpeq0, hsblk0, hsperm0, hsib0, _⟩
  cases hpeq0
  have hso0 : 0 ≤ so.toInt := (inBounds_iff.mp hsib0).1
  have hnd_v' : StreamsDisjoint v' :=
    hnd_v.addStream hso0 (fun x hx => hsep x.1 x.2 hx)
  have hiw_nd : iw.ownedList.Nodup := hiw_inv.1.1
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
    exact nodup_append_of_disj_ca hiw_nd hnd_all hiw_not_old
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
  have hm0_ok : ∀ b, (m0.blocks b).isSome = true → b ≠ os0.errnoBlk →
      ¬ TouchesBlock [(sb, so.toInt.toNat, so.toInt.toNat + 112)] b ∧ ¬ False ∧ ¬ False := by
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
  have hsw_old : ∀ p ∈ streamWits, StreamStateInv prog.tags gEnv m p.1 p.2.kind p.2 ∧ p.1.1 ∉ p.2.ownedList :=
    fun p hp => ⟨(hst p hp).1, fun hm => (hst p hp).2.1 ((hown p.1.1).mpr (mem_allOwnedList_of_stream hp hm))⟩
  have hsw_off0 : ∀ p ∈ streamWits, 0 ≤ p.1.2.toInt := fun p hp =>
    hnd_v.2.1 (p.1, p.2.kind) (hms ▸ List.mem_map.mpr ⟨p, hp, rfl⟩)
  have ⟨⟨hunt_sw, hunt_gz⟩, hunt_gzb⟩ := LocalEffect_to_ZlibInv_untouched_others_range'
    (owned' := owned') (zStreamLayoutOK_of_init hAll) (LocalEffect.to_osLocalEffect heff)
    hsw_old hsw_off0 hgz hroG
    (fun _ => True) (fun _ => True)
    (fun p hp _ => by
      obtain ⟨hp_inv, hp_not_own, hp_not_win⟩ := hst p hp
      have hp_in_v : (p.1, p.2.kind) ∈ v.streams := hms ▸ List.mem_map.mpr ⟨p, hp, rfl⟩
      have hp_some : (m.blocks p.1.1).isSome = true := hInv.stream_blk_some hp_in_v
      have hp_ne_err : p.1.1 ≠ os.errnoBlk := hInv.stream_ne_errno hp_in_v
      have hpo0 : 0 ≤ p.1.2.toInt := hsw_off0 p hp
      have hsep_p := hsep p.1 p.2.kind hp_in_v
      refine ⟨⟨by
          intro r hr hrb; simp only [List.mem_singleton] at hr; subst hr; dsimp only at hrb ⊢
          simp only [SeparatedSlices, DisjointByteRanges] at hsep_p
          rcases hsep_p with h | h | h | h | h
          · omega
          · omega
          · exact False.elim (h hrb)
          · exact Or.inl (by omega)
          · exact Or.inr (by omega),
        id, id, hp_ne_err, fun _ => rfl⟩,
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
        fun ho' => ((hown'_iff p.1.1).mp ho').elim hp_not_own (hnot_iw_of_some p.1.1 hp_some)⟩)
    (fun gw hgw _ y hy => ⟨by
        rintro ⟨r, hr, hrb⟩; simp at hr; subst hr; dsimp only at hrb; subst hrb
        exact hsb_not_own ((hown sb).mpr (mem_allOwnedList_of_gz hgw hy)),
      id, id,
      fun heq => (hInv.owned_heap_not_m0 ((hown y).mpr (mem_allOwnedList_of_gz hgw hy))).2.2
        (heq.trans hBase.errnoBlkEq),
      fun _ => rfl⟩)
  have hsw_inv' : ∀ p' ∈ streamWits',
      StreamStateInv prog.tags gEnv m' p'.1 p'.2.kind p'.2 ∧ ¬ owned' p'.1.1 ∧
      (∀ ibw, p'.2 = .inflateBack ibw → ¬ owned' ibw.winBid) := by
    intro p' hp'
    rcases List.mem_cons.mp hp' with rfl | hpt
    · refine ⟨⟨hiw_inv, hdt⟩, fun ho' => ((hown'_iff sb).mp ho').elim hsb_not_own
        (fun hm => (hiw_fresh sb hm).2.2.2 rfl), fun _ h => by cases h⟩
    · exact hunt_sw p' hpt trivial
  exact ⟨owned', hown'_iff, ⟨hownf, fun b hb => Or.inr ((hown'_iff b).mpr (Or.inl hb))⟩,
    LocalEffect_to_ZlibInv hInv heff hm0_ok streamWits' gzWits hms' hmg hnd_v' hnd_all'
      (fun _ => Iff.rfl) hsw_inv' (fun gw hgw => hunt_gz gw hgw trivial)
      (fun gw hgw => hInv.gzSafe_of_blocks hmg hgw (hunt_gzb gw hgw trivial _ (by simp [GzWitness.ownedList]))
        (congrArg OSState.strerrorBlk heff.2.1))
      (fun gw hgw => hInv.gzRest_of_blocks hmg hgw (hunt_gzb gw hgw trivial _ (by simp [GzWitness.ownedList]))) (fun key k hbk hold => by
        have hbk' : (key, k) ∈ (v.addStream (.ptr sb so) .deflate).streams := hbk
        simp only [ClientView.addStream, List.mem_cons] at hbk'
        rcases hbk' with h | h
        · cases h; exact ⟨sblk0, hsblk0, hsperm0⟩
        · exact absurd h hold)
      (Or.inl (errno_fp_single (mb := fun _ => False) hsb_ne_err id))⟩

end Zlib.Proof.DeflateApi

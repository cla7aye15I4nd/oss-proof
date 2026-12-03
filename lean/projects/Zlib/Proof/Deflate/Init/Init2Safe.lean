import Zlib.Proof.Deflate.Init.Basic
import Zlib.Proof.Deflate.Init.EndPartial
import Zlib.Proof.Inflate.SyncCopy

/-!
# `deflateInit2_`: corrected post and public API safety (`Zlib.Proof.DeflateInit2Safe`)

`FrozenDeflateInit2PostBase` does not state `total_in = total_out = 0` on success (needed for the
contract's `stream_init_post`) and only gives an existential `LocalEffect`. `DeflateInit2Post2`
adds both (the totals come from `DeflateResetLivePost`, which already states them).
-/

namespace Zlib.Proof

open C99 Machine C99.Sem C99.Proof VCGen Zlib.Spec Zlib.Deflate

set_option maxRecDepth 200000
set_option maxHeartbeats 1600000

private theorem nodup_append_of_disj_aux_i2 {α : Type _} {l₁ l₂ : List α}
    (h1 : l₁.Nodup) (h2 : l₂.Nodup) (hd : ∀ x, x ∈ l₁ → x ∉ l₂) :
    (l₁ ++ l₂).Nodup := by
  induction l₁ with
  | nil => simpa using h2
  | cons a t ih =>
    rw [List.nodup_cons] at h1
    simp only [List.cons_append, List.nodup_cons, List.mem_append, not_or]
    exact ⟨⟨h1.1, hd a (.head _)⟩, ih h1.2 (fun x hx => hd x (.tail _ hx))⟩

private theorem stream_ne_errno_aux_i2 {prog : Prog} {gEnv : Env} {m0 m : Mem} {os0 os : OSState}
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

theorem ZlibInv.add_deflate_stream
    {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {v : ClientView} {owned : BlockSet} {m m' : Mem} {os : OSState}
    {sb : BlockId} {soff : Int64} {iw : DeflateWitness}
    (hInv : ZlibInv prog gEnv m0 os0 v owned m os)
    (hsep : ∀ key k, (key, k) ∈ v.streams → SeparatedSlices (.ptr sb soff) 112 (.ptr key.1 key.2) 112)
    (hsb_tc : TypedCell prog.tags m (.ptr sb soff) (.structTy "z_stream_s"))
    (hsb_not_own : ¬ owned sb)
    (hiw_inv : DeflateStateInv prog.tags gEnv m' (.ptr sb soff) iw)
    (hdt : ∃ dt, readIntField? prog.tags m' (.ptr sb soff) "z_stream_s" "data_type" = some dt)
    (hslk' : DeflateRestSlack prog.tags m' iw)
    (hiw_fresh : ∀ b ∈ iw.ownedList, (m.blocks b).isNone = true ∧ (m0.blocks b).isNone = true ∧
      b ≠ os0.errnoBlk ∧ b ≠ sb)
    (heff : LocalEffect m m' os os [(sb, soff.toInt.toNat, soff.toInt.toNat + 112)] (fun _ => False) (fun b => b ∈ iw.ownedList) (fun _ => False)) :
    ∃ owned',
      (∀ b, owned' b ↔ owned b ∨ b ∈ iw.ownedList) ∧
      OwnershipStep m m' owned owned' ∧
      ZlibInv prog gEnv m0 os0 (v.addStream (.ptr sb soff) .deflate) owned' m' os := by
  rcases hInv with ⟨hBase, hAll, hNonErr, hErrmsg, streamWits, gzWits, hms, hmg, hnd_v, hnd_all, hown, hst, hgz, hstr⟩
  have hInv : ZlibInv prog gEnv m0 os0 v owned m os :=
    ⟨hBase, hAll, hNonErr, hErrmsg, streamWits, gzWits, hms, hmg, hnd_v, hnd_all, hown, hst, hgz, hstr⟩
  let streamWits' := ((sb, soff), .deflate iw) :: streamWits
  let v' := v.addStream (.ptr sb soff) .deflate
  let owned' : BlockSet := fun b => b ∈ allOwnedList streamWits' gzWits
  have hms' : streamWits'.map (fun p => (p.1, p.2.kind)) = v'.streams := by
    simp only [streamWits', v', ClientView.addStream, List.map_cons, hms]; rfl
  have hsb_ne_err := hInv.ne_errno_of_zstream hsb_tc
  rcases hsb_tc with ⟨_, _, sblk0, hpeq0, hsblk0, hsperm0, hsib0, _⟩
  cases hpeq0
  have hsoff0 : 0 ≤ soff.toInt := (inBounds_iff.mp hsib0).1
  have hnd_v' : StreamsDisjoint v' :=
    hnd_v.addStream hsoff0 (fun x hx => hsep x.1 x.2 hx)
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
    exact nodup_append_of_disj_aux_i2 hiw_nd hnd_all hiw_not_old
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
      ¬ TouchesBlock [(sb, soff.toInt.toNat, soff.toInt.toNat + 112)] b ∧ ¬ False ∧ ¬ False := by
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
      have hp_some : (m.blocks p.1.1).isSome = true := by
        have hst_f := hp_inv.state_eq
        have hp_ne_st : p.1.1 ≠ p.2.stBid := fun heq => hp_not_own (heq ▸ (hown p.2.stBid).mpr (mem_allOwnedList_of_stream hp p.2.stBid_mem_ownedList))
        obtain ⟨_, live⟩ := readField?_ptr_ne_some_blk hp_ne_st hst_f
        simp [live]
      have hp_ne_err : p.1.1 ≠ os.errnoBlk := stream_ne_errno_aux_i2 hInv hp_inv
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
    · refine ⟨⟨hiw_inv, hdt, hslk'⟩, fun ho' => ((hown'_iff sb).mp ho').elim hsb_not_own
        (fun hm => (hiw_fresh sb hm).2.2.2 rfl), fun _ h => by cases h⟩
    · exact hunt_sw p' hpt trivial
  exact ⟨owned', hown'_iff, ⟨hownf, fun b hb => Or.inr ((hown'_iff b).mpr (Or.inl hb))⟩,
    LocalEffect_to_ZlibInv hInv heff hm0_ok streamWits' gzWits hms' hmg hnd_v' hnd_all'
      (fun _ => Iff.rfl) hsw_inv' (fun gw hgw => hunt_gz gw hgw trivial)
      (fun gw hgw => hInv.gzSafe_of_blocks hmg hgw (hunt_gzb gw hgw trivial _ (by simp [GzWitness.ownedList])) (congrArg OSState.strerrorBlk heff.2.1))
      (fun gw hgw => hInv.gzRest_of_blocks hmg hgw (hunt_gzb gw hgw trivial _ (by simp [GzWitness.ownedList]))) (fun key k hbk hold => by
        have hbk' : (key, k) ∈ (v.addStream (.ptr sb soff) .deflate).streams := hbk
        simp only [ClientView.addStream, List.mem_cons] at hbk'
        rcases hbk' with h | h
        · cases h; exact ⟨sblk0, hsblk0, hsperm0⟩
        · exact absurd h hold)
      (Or.inl (errno_fp_single (mb := fun _ => False) hsb_ne_err id))⟩

theorem le_roExt_empty_i2 {m m' : Mem} {os : OSState}
    (heff : LocalEffect m m' os os [] (fun _ => False) (fun _ => False) (fun _ => False)) :
    ROExt m m' := by
  refine ⟨heff.1, fun b hlt => ?_, fun b blk hge hs => ?_⟩
  · cases hm : m.blocks b with
    | none =>
      cases hm' : m'.blocks b with
      | none => rfl
      | some blk' => exact absurd hlt (Nat.not_lt.mpr (heff.2.2.2.2.2 b blk' hm hm').1)
    | some blk => exact (heff.2.2.1 b (by simp [hm]) (touchesBlock_nil b) id id).trans hm
  · obtain ⟨_, _, hor⟩ := heff.2.2.2.2.2 b blk (m.fresh b hge) hs
    exact hor.elim id (fun hf => False.elim hf.1)

/-- Corrected post for `deflateInit2_` (now the frozen `FrozenDeflateInit2Post`). -/
abbrev DeflateInit2Post2 := @FrozenDeflateInit2Post

/-- Named hypothesis: the `deflateInit2_` body VC against the corrected post, with the
partial-state `deflateEnd` spec for the failure path. -/
def DeflateInit2VC2 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) : Prop :=
  vcFn prog zlibPointerConfig (deflateInit2Specs h userExt (deflateEndPartialSpec h userExt))
    deflateTU_fn_deflateInit2_ deflateInit2Ann
    (DeflateInit2Pre prog gEnv m0 os0) (DeflateInit2Post2 prog gEnv m0 os0)

noncomputable def deflateInit2Spec2 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) (hvc : DeflateInit2VC2 h userExt) :
    FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) deflateTU_fn_deflateInit2_
      (DeflateInit2Pre prog gEnv m0 os0) (DeflateInit2Post2 prog gEnv m0 os0) := by
  refine FrozenCallSpec.of_vcFn_localEffect (deflateInit2Specs h userExt (deflateEndPartialSpec h userExt))
    deflateTU_fn_deflateInit2_ deflateInit2Ann
    (DeflateInit2Pre prog gEnv m0 os0) (DeflateInit2Post2 prog gEnv m0 os0)
    h.prog_fns_deflateInit2_ deflateInit2Ann_erase
    (fun p hp => by
      simp [deflateTU_fn_deflateInit2_] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl)
    (Or.inl rfl) ?heff ?ext ?mono ?drop hvc
  case heff =>
    rintro m_clean m m' os os' args rv bs hslot
      ⟨_, strm0, _, _, _, _, _, _, _, rfl, _, hst0⟩ ⟨⟨_, strm1, mr, mb, alloced, hhd, heff, htouch, _⟩, _⟩
    simp only [List.head?_cons, Option.some.injEq] at hhd; subst hhd
    refine ⟨mr, mb, alloced, (fun _ => False), heff, fun x hx => ⟨?_, ?_⟩⟩
    · intro ht; have hpb := htouch x (Or.inl ht)
      rcases hst0 with rfl | ⟨sb, so, rfl, ⟨_, _, sblk, hp, hsb, _⟩, _⟩
      · simp [PtrBlock] at hpb
      · cases hp; simp only [PtrBlock, Option.some.injEq] at hpb; subst hpb; exact hslot.not_mem_of_some hsb hx
    · intro hm; have hpb := htouch x (Or.inr hm)
      rcases hst0 with rfl | ⟨sb, so, rfl, ⟨_, _, sblk, hp, hsb, _⟩, _⟩
      · simp [PtrBlock] at hpb
      · cases hp; simp only [PtrBlock, Option.some.injEq] at hpb; subst hpb; exact hslot.not_mem_of_some hsb hx
  case ext =>
    rintro m0' m1 m2 os0' os' args rv hle hblks ⟨hfroz, htot⟩
    refine ⟨frozenDeflateInit2Post_ext hle hblks hfroz, fun sp r hhd hr => (htot sp r hhd hr).imp ?_ ?_⟩
    · rintro ⟨hr0, sb, so, dw, hsp0, ht1, ht2, hinv, heff0, hslk0⟩
      subst hsp0
      exact ⟨hr0, sb, so, dw, rfl, (readNatField?_congr_block prog.tags (hblks sb)).trans ht1,
        (readNatField?_congr_block prog.tags (hblks sb)).trans ht2,
        Zlib.Proof.TreesCore.deflateStateInv_congr_all hblks hinv, heff0.post_ext hle hblks,
        hslk0.congr_block (hblks _)⟩
    · rintro ⟨hne0, hnull, hptr⟩
      exact ⟨hne0, fun hn => (hnull hn).post_ext hle hblks, fun sb so hp =>
        ⟨(hptr sb so hp).1.post_ext hle hblks,
         fun fld hf => by
           have := (hptr sb so hp).2.1 fld hf
           rw [hp] at this ⊢; rw [readField?_congr_block prog.tags (hblks sb)]; exact this,
         by
           have := (hptr sb so hp).2.2
           rw [hp] at this ⊢; rw [readField?_congr_block prog.tags (hblks sb)]
           exact this⟩⟩
  case mono => exact fun hslot hpre => deflateInit2Pre_stack_ext hslot hpre
  case drop =>
    rintro m_clean m m_after os os' args rv bs hslot hstk hpre ⟨hfroz, htot⟩
    have hfd := frozenDeflateInit2Post_stack_drop hslot hstk hpre hfroz
    rcases hpre with ⟨_, strm0, _, _, _, _, _, _, _, rfl, _, hst0⟩
    have hos_eq : os' = os := hfroz.1.1; subst hos_eq
    refine ⟨hfd, fun sp r hhd hr => ?_⟩
    simp only [List.head?_cons, Option.some.injEq] at hhd; subst hhd
    exact (htot strm0 r rfl hr).imp
      (fun ⟨hr0, sb, so, dw, hsp0, ht1, ht2, hinv_a, heff0, hslk0⟩ => by
        subst hsp0
        rcases hst0 with hbad | ⟨sb', so', hpt, ⟨_, _, sblk0, hp2, hsb0, _⟩, _⟩
        · cases hbad
        injection hpt with h1 h2; subst h1 h2; cases hp2
        have hnot_sb := hslot.not_mem_of_some hsb0
        have hdsb := dropBlks_blocks_not_mem m_after bs hnot_sb
        exact ⟨hr0, sb, so, dw, rfl,
          (readNatField?_congr_block prog.tags hdsb).trans ht1,
          (readNatField?_congr_block prog.tags hdsb).trans ht2,
          Zlib.Proof.TreesCore.stackSlotExt_drop_deflateStateInv hslot hstk hnot_sb hinv_a,
          heff0.post_drop hslot (fun _ _ h => False.elim h), by
            have hst_nm : dw.stBid ∉ bs := fun hm => by
              obtain ⟨b0, hb0, hk0⟩ := hslot.is_stack _ hm
              have hb1 := hstk _ hm b0 hb0 hk0
              obtain ⟨stb, hstb, hstk', _⟩ := hinv_a.1.2.1
              rw [hb1] at hstb; cases hstb; rw [hk0] at hstk'; cases hstk'
            exact hslk0.congr_block (dropBlks_blocks_not_mem m_after bs hst_nm)⟩)
      (fun ⟨hne0, hnull, hptr⟩ =>
        ⟨hne0, fun hn => (hnull hn).post_drop hslot (fun _ _ h => False.elim h),
          fun sb so hp => by
            have hnot : sb ∉ bs := by
              rcases hst0 with hbad | ⟨sb', so', hpt, ⟨b2, o2, sblk0, hp2, hsb0, _⟩, _⟩
              · rw [hp] at hbad; cases hbad
              · have e : sb = b2 := (Val.ptr.inj (hp.symm.trans hp2)).1
                rw [e]; exact hslot.not_mem_of_some hsb0
            subst hp
            have hd := dropBlks_blocks_not_mem m_after bs hnot
            have hc := hslot.agree sb hnot
            refine ⟨(hptr sb so rfl).1.post_drop hslot (fun _ _ h => False.elim h), fun fld hf => ?_, ?_⟩
            · rw [readField?_congr_block prog.tags hd, (hptr sb so rfl).2.1 fld hf,
                readField?_congr_block prog.tags hc]
            · rw [readField?_congr_block prog.tags hd, ← readField?_congr_block prog.tags hc]
              exact (hptr sb so rfl).2.2⟩)

theorem argsWellTyped_8_i2 {prog : Prog} {t0 t1 t2 t3 t4 t5 t6 t7 : CTy} {args : List Val}
    (hawt : Zlib.Spec.ArgsWellTyped prog [t0, t1, t2, t3, t4, t5, t6, t7] false args) :
    ∃ a0 a1 a2 a3 a4 a5 a6 a7, args = [a0, a1, a2, a3, a4, a5, a6, a7] ∧
      Zlib.Spec.ValHasCTy t0 a0 ∧ Zlib.Spec.ValHasCTy t1 a1 ∧
      Zlib.Spec.ValHasCTy t2 a2 ∧ Zlib.Spec.ValHasCTy t3 a3 ∧
      Zlib.Spec.ValHasCTy t4 a4 ∧ Zlib.Spec.ValHasCTy t5 a5 ∧
      Zlib.Spec.ValHasCTy t6 a6 ∧ Zlib.Spec.ValHasCTy t7 a7 := by
  rcases hawt with ⟨hlen, hval, _⟩
  simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons, List.length_nil] at hlen
  cases args with | nil => simp at hlen | cons a0 r0 =>
  cases r0 with | nil => simp at hlen | cons a1 r1 =>
  cases r1 with | nil => simp at hlen | cons a2 r2 =>
  cases r2 with | nil => simp at hlen | cons a3 r3 =>
  cases r3 with | nil => simp at hlen | cons a4 r4 =>
  cases r4 with | nil => simp at hlen | cons a5 r5 =>
  cases r5 with | nil => simp at hlen | cons a6 r6 =>
  cases r6 with | nil => simp at hlen | cons a7 r7 =>
  cases r7 with
  | cons _ _ => simp at hlen
  | nil =>
    have hv0 := hval 0 (by simp)
    have hv1 := hval 1 (by simp)
    have hv2 := hval 2 (by simp)
    have hv3 := hval 3 (by simp)
    have hv4 := hval 4 (by simp)
    have hv5 := hval 5 (by simp)
    have hv6 := hval 6 (by simp)
    have hv7 := hval 7 (by simp)
    simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, List.getElem_cons_zero,
      List.getElem_cons_succ] at hv0 hv1 hv2 hv3 hv4 hv5 hv6 hv7
    exact ⟨a0, a1, a2, a3, a4, a5, a6, a7, rfl, hv0, hv1, hv2, hv3, hv4, hv5, hv6, hv7⟩

/-- End-to-end public API safety for `Zlib.Deflate.deflateInit2__contract`, given the body VC
`DeflateInit2VC2` (named hypothesis). -/
theorem deflateInit2__safe {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {userWrite : BlockSet} {userExt : ExtHandler}
    (h : InitLibzAllProps prog gEnv m0 os0) (hvc : DeflateInit2VC2 h userExt) :
    Zlib.Spec.ContractSafe prog gEnv (Zlib.Spec.zlibExt userExt)
      (ZlibInv prog gEnv m0 os0) userWrite Zlib.Deflate.deflateInit2__contract := by
  refine (deflateInit2Spec2 h userExt hvc).to_contractSafe_inv
    rfl ⟨rfl, rfl⟩ h.prog_fnProtos_deflateInit2_ rfl
    (fun p hp => by
      simp [deflateTU_fn_deflateInit2_] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [IsSimpleParamTy, CTy.unqual])
    (fun _ _ _ _ hInv hv => hInv.empty_owned hv)
    (fun v owned m os args hInv hcp hawt => by
      obtain ⟨strm, lv, me, wb, ml, st, ver, ss, rfl, _, ⟨lvB, rfl⟩, ⟨meB, rfl⟩, ⟨wbB, rfl⟩, ⟨mlB, rfl⟩,
        ⟨stB, rfl⟩, _, ⟨ssB, rfl⟩⟩ := argsWellTyped_8_i2 hawt
      rcases hcp with ⟨hisr, hver⟩
      refine ⟨hInv.toLibGlobalsOk, strm, lvB, meB, wbB, mlB, stB, ssB, ver, rfl, hver, hisr.imp id ?_⟩
      rintro ⟨htc, _, _, hza, hzf⟩
      rcases htc with ⟨sb, so, sblk, rfl, hsb, hsp, hsin, hsal⟩
      have htc' : TypedCell prog.tags m (.ptr sb so) (.structTy "z_stream_s") :=
        ⟨sb, so, sblk, rfl, hsb, hsp, hsin, hsal⟩
      obtain ⟨hm0_none, hne_err⟩ := Zlib.Proof.InflateSyncCopy.zStream_cell_fresh_m0 h hInv htc'
      exact ⟨sb, so, rfl, htc', hm0_none, hne_err, ⟨.null, hza, Or.inl rfl⟩, ⟨.null, hzf, Or.inl rfl⟩⟩)
    (fun v owned m os args ret m' os' hInv hcp hawt hpo => ?_)
  obtain ⟨strm, lv, me, wb, ml, st, ver, ss, rfl, _, ⟨lvB, rfl⟩, ⟨meB, rfl⟩, ⟨wbB, rfl⟩, ⟨mlB, rfl⟩,
    ⟨stB, rfl⟩, _, ⟨ssB, rfl⟩⟩ := argsWellTyped_8_i2 hawt
  rcases hpo with ⟨⟨⟨hos_eq, _, strm1, _, _, _, _, _, _, _, r, hargs1, rfl, _, hor⟩, _⟩, htot⟩
  subst os'
  have hs1 : strm1 = strm := by injection hargs1 with h1; exact h1.symm
  subst hs1
  rcases htot strm1 r rfl rfl with
    ⟨hr0, sb, so, dw, rfl, htin, htout, hinv0, heff0, hslk0⟩ | ⟨hne0, hnull_eff, hptr_eff⟩
  · rcases hor with ⟨_, sb', so', dw', hpt, hsbn, hnone, hfresh, hinv', hacc, hgz, _, h4f, _, _, _, _⟩ | ⟨hbad, _⟩
    · injection hpt with h1 h2; subst h1 h2
      have := deflateStateInv_unique_de hinv' hinv0; subst this
      have hr0_bv : r = 0 := BitVec.eq_of_toInt_eq (by dsimp only [IntKind.bits] at *; rw [hr0]; rfl)
      subst hr0_bv
      rcases hcp.1 with hbad | ⟨htc0, hdisj0, hsep_st, _, _⟩
      · cases hbad
      have hsb_not_own : ¬ owned sb := hdisj0 sb rfl
      have hso0 : 0 ≤ so.toInt := by
        rcases htc0 with ⟨_, _, _, hpt, _, _, hin, _⟩; cases hpt; exact (inBounds_iff.mp hin).1
      have heff_dw : LocalEffect m m' os os [(sb, so.toInt.toNat, so.toInt.toNat + 112)] (fun _ => False) (fun b => b ∈ dw'.ownedList)
          (fun _ => False) := by simpa using heff0
      have hdw_fresh : ∀ b ∈ dw'.ownedList, (m.blocks b).isNone = true ∧ (m0.blocks b).isNone = true ∧
          b ≠ os0.errnoBlk ∧ b ≠ sb := fun b hb =>
        ⟨hnone b hb, (hfresh b hb).1, (hfresh b hb).2, fun e => hsbn (e ▸ hb)⟩
      have hsep112 : ∀ key k, (key, k) ∈ v.streams → SeparatedSlices (.ptr sb so) 112 (.ptr key.1 key.2) 112 := by
        intro key k hmem
        have hsz : sizeofTy prog.tags (.structTy "z_stream_s") = 112 := (zStreamLayoutOK_of_init h).sizeEq
        simpa only [hsz] using hsep_st (key, k) hmem
      obtain ⟨owned', hown_iff, hownf, hInv'⟩ :=
        ZlibInv.add_deflate_stream hInv hsep112 htc0 hsb_not_own hinv0 hacc.2.2.2 hslk0 hdw_fresh heff_dw
      have htc' : TypedCell prog.tags m' (.ptr sb so) (.structTy "z_stream_s") := by
        rcases htc0 with ⟨_, _, sblk0, hp, hsb0, hp0, hin0, hal0⟩; cases hp
        obtain ⟨sblk', hsb, hmeta, _⟩ := heff_dw.2.2.2.1 sb sblk0 hsb0 (Or.inl ⟨_, .head _, rfl⟩) id
        exact ⟨sb, so, sblk', rfl, hsb, hmeta.2.2.1.trans hp0,
          by simpa [Mem.inBounds, hmeta.1] using hin0, by simpa [Mem.isAligned, hmeta.2.2.2.2] using hal0⟩
      obtain ⟨stblk', hst', hstk', _⟩ := hinv0.1.2.1
      have hsip : StreamInitPost prog.tags m m' (.ptr sb so) true :=
        ⟨htc', htin, htout, h4f, dw'.stBid, stblk', hnone _ (by simp [DeflateWitness.ownedList]), hst', hstk',
          hinv0.1.2.2.1, hgz⟩
      refine ⟨.int .i32 0, C99.Proof.castVal_int_self m' .i32 0,
        [(sb, so.toInt.toNat, so.toInt.toNat + 112)], (fun _ => False), (fun b => b ∈ dw'.ownedList), (fun _ => False),
        owned', v.addStream (.ptr sb so) .deflate,
        LocalEffect.to_osLocalEffect heff_dw,
        (fun b _ htm => by
          rcases htm with ⟨rg, hrg, hrb⟩ | h' | h'
          · simp at hrg; subst hrg; subst hrb; exact Or.inr (Or.inr (Or.inl ⟨.ptr sb so, .head _, rfl⟩))
          · exact False.elim h'
          · exact False.elim h'),
        (fun b ha => (hown_iff b).mpr (Or.inr ha)), hownf, ?_, hInv',
        fun _ => ⟨fun rg hrg => by simp only [List.mem_singleton] at hrg; subst hrg; exact Or.inl ⟨sb, so, rfl, hso0, rfl, rfl, rfl⟩,
          (fun _ h => h.elim), (fun _ h => h.elim)⟩⟩
      simp only [Zlib.Deflate.deflateInit2__contract,
        show (Int32.ofBitVec (0 : BitVec IntKind.i32.bits) == 0) = true from rfl, ↓reduceIte]
      exact ⟨trivial, Or.inr hsip⟩
    · exact absurd hr0 hbad
  · have hr_ne0 : Int32.ofBitVec r ≠ 0 := fun h0 => hne0 (by
      have hbv0 : r = 0 := congrArg Int32.toBitVec h0
      dsimp only [IntKind.bits] at *; rw [hbv0]; rfl)
    have hr_beq : (Int32.ofBitVec r == 0) = false := beq_false_of_ne hr_ne0
    rcases hcp.1 with rfl | ⟨htc0, hdisj0, hsep_st, _, _⟩
    · have heff_n := hnull_eff rfl
      refine ⟨.int .i32 r, C99.Proof.castVal_int_self m' .i32 r,
        [], (fun _ => False), (fun _ => False), (fun _ => False), owned, v,
        LocalEffect.to_osLocalEffect heff_n,
        (fun b _ htm => by
          rcases htm with h' | h' | h'
          · exact False.elim (touchesBlock_nil b h')
          · exact False.elim h'
          · exact False.elim h'),
        (fun _ h' => False.elim h'), ownershipStep_same,
        by simp only [Zlib.Deflate.deflateInit2__contract, hr_beq, Bool.false_eq_true, ↓reduceIte]
           exact ⟨trivial, Or.inl hr_ne0⟩,
        hInv.roExt (le_roExt_empty_i2 heff_n),
        fun _ => ⟨(fun _ h => by cases h), (fun _ h => h.elim), (fun _ h => h.elim)⟩⟩
    · obtain ⟨sb, so, sblk0, rfl, hsb0, hp0, hin0, _⟩ := htc0
      have hso0 : 0 ≤ so.toInt := (inBounds_iff.mp hin0).1
      have heff_p : LocalEffect m m' os os [(sb, so.toInt.toNat, so.toInt.toNat + 112)] (fun _ => False) (fun _ => False) (fun _ => False) := by
        simpa using (hptr_eff sb so rfl).1
      have hsb_ne_e := hInv.ne_errno_of_zstream ⟨sb, so, sblk0, rfl, hsb0, hp0, hin0, ‹_›⟩
      have hnd_v : StreamsDisjoint v := hInv.streamsDisjoint
      have hInv' : ZlibInv prog gEnv m0 os0 v owned m' os :=
        Zlib.Proof.InflateAux.ZlibInv.mut_user_ranges (hmr_err := (errno_fp_single (mb := fun _ => False) hsb_ne_e id).1) hInv heff_p
          (fun rg hrg => by simp at hrg; subst hrg; exact ⟨sblk0, hsb0, hp0⟩)
          (fun b hb => by rcases hb with ⟨rg, hrg, hrb⟩; simp at hrg; subst hrg; subst hrb; exact hdisj0 sb rfl)
          (fun key k hbk => Or.inr (by
            have hsz : sizeofTy prog.tags (.structTy "z_stream_s") = 112 := (zStreamLayoutOK_of_init h).sizeEq
            have hsep : SeparatedSlices (.ptr sb so) 112 (.ptr key.1 key.2) 112 := by
              simpa only [hsz] using hsep_st (key, k) hbk
            have hko0 : 0 ≤ key.2.toInt := hnd_v.2.1 (key, k) hbk
            obtain ⟨blk, hblk⟩ := Option.isSome_iff_exists.mp (hInv.stream_blk_some hbk)
            obtain ⟨blk', hblk', hmeta, hbytes⟩ := OSLocalEffect.block_bytes_eq_on_range
              (LocalEffect.to_osLocalEffect heff_p) hblk
              (lo := key.2.toInt.toNat) (hi := key.2.toInt.toNat + 112)
              (fun rg hrg hrb => by
                simp only [List.mem_singleton] at hrg; subst hrg; dsimp only at hrb ⊢
                simp only [SeparatedSlices, DisjointByteRanges] at hsep
                rcases hsep with h1 | h1 | h1 | h1 | h1
                · omega
                · omega
                · exact False.elim (h1 hrb)
                · exact Or.inl (by omega)
                · exact Or.inr (by omega))
              id id (hInv.stream_ne_errno hbk) (fun _ => rfl)
            exact readField?_zstream_protected_eq (zStreamLayoutOK_of_init h) hblk hblk' hmeta hko0 hbytes))
          (fun _ h' => False.elim h')
      refine ⟨.int .i32 r, C99.Proof.castVal_int_self m' .i32 r,
        [(sb, so.toInt.toNat, so.toInt.toNat + 112)], (fun _ => False), (fun _ => False), (fun _ => False), owned, v,
        LocalEffect.to_osLocalEffect heff_p,
        (fun b _ htm => by
          rcases htm with ⟨rg, hrg, hrb⟩ | h' | h'
          · simp at hrg; subst hrg; subst hrb; exact Or.inr (Or.inr (Or.inl ⟨.ptr sb so, .head _, rfl⟩))
          · exact False.elim h'
          · exact False.elim h'),
        (fun _ h' => False.elim h'), ownershipStep_same,
        by simp only [Zlib.Deflate.deflateInit2__contract, hr_beq, Bool.false_eq_true, ↓reduceIte]
           exact ⟨trivial, Or.inl hr_ne0⟩,
        hInv',
        fun _ => ⟨fun rg hrg => by simp only [List.mem_singleton] at hrg; subst hrg; exact Or.inl ⟨sb, so, rfl, hso0, rfl, rfl, rfl⟩,
          (fun _ h => h.elim), (fun _ h => h.elim)⟩⟩

end Zlib.Proof

import Zlib.Proof.Gzwrite.Api.Close.W
import Zlib.Proof.Gzwrite.Api.Close.W1

/-! # `gzclose_w`: the corrected post and the handle removal (`Zlib.Proof.GzwriteApiCloseW2`)

Write-mode copies of the `gzclose_r` closing lemmas (`GzreadPubCloseR3` / `R9`, used read-only):
`gzwa_zlibInv_remove_gz` (`ZlibInv` with the closed handle removed; witness uniqueness by `gzWitness_eq_of_inv`),
`gzwa_closeW_final` (the frozen post from the accumulated effect `GzwaCwEff gw`, every block of `gw` gone),
`GzwaCloseWPostC` (the frozen post with the effect restricted to `gw.ownedList` and `errno`),
`gzwa_closeW_finalC`, `gzwa_closeW_noopC`, `gzwa_closeWPostC_frozen`. -/

namespace Zlib.Proof.GzwriteApi
open C99 Machine C99.Sem C99.Proof VCGen Zlib.Spec Zlib.Gzwrite Zlib.Proof Zlib.Proof.GzlibCore
set_option maxRecDepth 200000

theorem gzwa_zlibInv_remove_gz {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {v : ClientView} {owned : BlockSet} {m m' : Mem} {os os' : OSState}
    {mr : List (BlockId × Nat × Nat)} {mb al fr : BlockId → Prop} {gw : GzWitness}
    (hInv : ZlibInv prog gEnv m0 os0 v owned m os) (hhas : gw.gzBid ∈ v.gzFiles)
    (hgw : GzStateInv prog.tags gEnv m gw)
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
  have e : gw0 = gw := gzWitness_eq_of_inv hgw0_bid hgw0_inv hgw
  subst e
  obtain ⟨hnd_sflat, hnd_gflat, hdisj_sg⟩ := gzwa_cw_nodup_append_disj hnd_all
  let gzWits' := gzWits.filter (fun g => g.gzBid != gw0.gzBid)
  let owned' : BlockSet := fun b => b ∈ allOwnedList streamWits gzWits'
  have hv' : v.closeGz (.ptr gw0.gzBid 0) m' = { v with gzFiles := v.gzFiles.filter (· != gw0.gzBid) } := by
    simp [ClientView.closeGz, PtrBlock, hgone gw0.gzBid (by simp [GzWitness.ownedList])]
  have hmg' : gzWits'.map GzWitness.gzBid = (v.closeGz (.ptr gw0.gzBid 0) m').gzFiles := by
    rw [hv', ← hmg, List.filter_map]; rfl
  have hnd_gflat' : (gzWits'.flatMap GzWitness.ownedList).Nodup :=
    gzwa_cw_nodup_flatMap_filter (fun g => g.gzBid != gw0.gzBid) hnd_gflat
  have hnd_all' : (allOwnedList streamWits gzWits').Nodup :=
    gzwa_cw_nodup_append_of_disj hnd_sflat hnd_gflat'
      (fun x hx1 hx2 => hdisj_sg x hx1 (gzwa_cw_mem_flatMap_filter_ne hx2))
  have hown'_sub : ∀ b, owned' b → owned b := by
    intro b hb
    apply (hown b).mpr
    simp only [owned', allOwnedList, List.mem_append] at hb ⊢
    exact hb.imp id gzwa_cw_mem_flatMap_filter_ne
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
      have hp_ne_err : p.1.1 ≠ os.errnoBlk := gzwa_cw_stream_ne_errno hInv hp_inv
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
      exact hunt y hyo (gzwa_cw_gz_owned_disj hnd_gflat hgw0_mem g hg (fun he => hne (he ▸ rfl)) y hy)
        (hown_ne_err y hyo))
  have hsw_inv' : ∀ p ∈ streamWits,
      StreamStateInv prog.tags gEnv m' p.1 p.2.kind p.2 ∧ ¬ owned' p.1.1 ∧
      (∀ ibw, p.2 = .inflateBack ibw → ¬ owned' ibw.winBid) := fun p hp => hunt_sw p hp trivial
  have hpg : ∀ g ∈ gzWits', g ∈ gzWits ∧ g.gzBid ≠ gw0.gzBid := fun g hg => by
    obtain ⟨hm, hne⟩ := List.mem_filter.mp hg
    exact ⟨hm, by simpa [bne_iff_ne] using hne⟩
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
    (Or.inl (by
      have hown_ne_err' : os.errnoBlk ∈ gw0.ownedList → False := fun h =>
        (hInv.owned_heap_not_m0 (hgw_own _ h)).2.2 hInv.toBaseInv.errnoBlkEq
      exact ⟨fun ht => hown_ne_err' (hmodO _ (Or.inl ht)), fun hm => hown_ne_err' (hmodO _ (Or.inr hm))⟩))⟩

/-- The frozen post of `gzclose_w` from the accumulated effect, when every block of the handle is gone. -/
theorem gzwa_closeW_final {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m m' : Mem} {os os' : OSState} {gw : GzWitness} {r : BitVec 32}
    (hgw : GzStateInv prog.tags gEnv m gw)
    (hmode : readIntField? prog.tags m (.ptr gw.gzBid 0) "gz_state" "mode" = some 31153)
    (E : GzwaCwEff gw m m' os os') (hgone : ∀ b ∈ gw.ownedList, m'.blocks b = none) :
    FrozenGzCloseWPost prog gEnv m0 os0 m os [.ptr gw.gzBid 0] (.int .i32 r) m' os' := by
  obtain ⟨mr, mb, al, fr, heff, hmod, hfr, hal, hbud, hstr⟩ := E
  refine ⟨fun v owned file hargs hInv hrdy => ?_, fun v owned file hargs hInv hrdy => ?_⟩
  all_goals
    simp only [List.cons.injEq, and_true] at hargs
    subst hargs
  · rcases hrdy with hc | ⟨_, gb, hpb, hhas⟩
    · cases hc
    simp only [PtrBlock, Option.some.injEq] at hpb
    subst hpb
    obtain ⟨owned', hsub, retained, hInv'⟩ := gzwa_zlibInv_remove_gz hInv hhas hgw heff (fun b hb => Or.inl (hmod b hb)) hfr hstr
      hgone hmod
    have hgo : ∀ b ∈ gw.ownedList, owned b := by
      obtain ⟨_, _, gw0, _, _, _, _, _, _, _, _, hb0, hi0, ho0, _⟩ := hInv.lookup_gz hhas
      have e : gw0 = gw := gzWitness_eq_of_inv hb0 hi0 hgw
      subst e; exact ho0
    refine ⟨owned', v.closeGz (.ptr gw.gzBid 0) m', ?_, hInv', ⟨fun b hb => Or.inl (hsub b hb), retained⟩,
      OSLocalEffect.to_osStepPreserved heff, ?_, OSLocalEffect.to_noHeapLeak heff (fun b ha => (hal b ha).elim),
      hInv'.empty_owned, OSLocalEffect.to_stackPostPreserved_lib hInv.toLibGlobalsOk heff hstr
        (fun b blk hb hk => ⟨fun ht => ?_, fun hm => ?_⟩), hbud⟩
    · exact ⟨rfl, fun empty b hb => (retained b hb).resolve_right (hInv'.empty_owned empty b)⟩
    · refine OSLocalEffect.to_framePreserved heff (fun b _ hna => ⟨fun ht => hna (Or.inl (hgo b (hmod b (Or.inl ht)))),
        fun hm => hna (Or.inl (hgo b (hmod b (Or.inr hm)))), fun hf => hna (Or.inl (hgo b (hfr b hf))),
        fun he => hna (Or.inr (Or.inr (Or.inr (Or.inl he)))), fun _ => hstr⟩)
        (fun b _ _ ha => hal b ha)
    · obtain ⟨_, hhb, hhk, _⟩ := (hInv.owned_heap_not_m0 (hgo b (hmod b (Or.inl ht)))).1
      rw [hb] at hhb; cases hhb; rw [hk] at hhk; cases hhk
    · obtain ⟨_, hhb, hhk, _⟩ := (hInv.owned_heap_not_m0 (hgo b (hmod b (Or.inr hm)))).1
      rw [hb] at hhb; cases hhb; rw [hk] at hhk; cases hhk
  · rcases hrdy with hc | ⟨_, gb, hpb, hhas⟩
    · cases hc
    simp only [PtrBlock, Option.some.injEq] at hpb
    subst hpb
    have hgo : ∀ b ∈ gw.ownedList, owned b := by
      obtain ⟨_, _, gw0, _, _, _, _, _, _, _, _, hb0, hi0, ho0, _⟩ := hInv.lookup_gz hhas
      have e : gw0 = gw := gzWitness_eq_of_inv hb0 hi0 hgw
      subst e; exact ho0
    exact Or.inr ⟨gw, rfl, hgw, hmode, ⟨mr, mb, al, fr, heff, fun b hb => Or.inl (hmod b hb),
      fun b hb => Or.inl (hfr b hb), hal, hbud⟩, hgone⟩

/-- The effect `gzclose_w` really has: none (`NULL`, write mode), or, for a write-mode handle `gw`, mutations and
frees of `gw`'s own blocks only (`errno` aside), nothing allocated, every block of `gw` gone, `strerror` and the
read budget unchanged. -/
def GzwaCloseWEff (prog : Prog) (gEnv : Env) (m : Mem) (os : OSState) (file : Val) (m' : Mem) (os' : OSState) : Prop :=
  (OSLocalEffect m m' os os' [] (fun _ => False) (fun _ => False) (fun _ => False) ∧
      os'.strerrorBlk = os.strerrorBlk ∧ os'.readBudget = os.readBudget) ∨
    ∃ gw : GzWitness, file = .ptr gw.gzBid 0 ∧ GzStateInv prog.tags gEnv m gw ∧
      readIntField? prog.tags m (.ptr gw.gzBid 0) "gz_state" "mode" = some 31153 ∧
      GzwaCwEff gw m m' os os' ∧ ∀ b ∈ gw.ownedList, m'.blocks b = none

/-- The `gzclose_w` post used by the body proof: the corrected frozen post itself (its effect clause
`GzHandleEffW` admits fresh blocks and a replaced `strerror` buffer). -/
def GzwaCloseWPostC (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (m : Mem) (os : OSState) (args : List Val) (ret : Val) (m' : Mem) (os' : OSState) : Prop :=
  FrozenGzCloseWPost prog gEnv m0 os0 m os args ret m' os'

theorem gzwa_closeWPostC_frozen {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m : Mem} {os : OSState} {args : List Val} {ret : Val} {m' : Mem} {os' : OSState}
    (h : GzwaCloseWPostC prog gEnv m0 os0 m os args ret m' os') : FrozenGzCloseWPost prog gEnv m0 os0 m os args ret m' os' :=
  h

theorem gzwa_closeW_finalC {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m m' : Mem} {os os' : OSState} {gw : GzWitness} {r : BitVec 32}
    (hgw : GzStateInv prog.tags gEnv m gw)
    (hmode : readIntField? prog.tags m (.ptr gw.gzBid 0) "gz_state" "mode" = some 31153)
    (E : GzwaCwEff gw m m' os os') (hgone : ∀ b ∈ gw.ownedList, m'.blocks b = none) :
    GzwaCloseWPostC prog gEnv m0 os0 m os [.ptr gw.gzBid 0] (.int .i32 r) m' os' :=
  gzwa_closeW_final hgw hmode E hgone

/-- An effect-free `gzclose_w` run (`NULL` handle or read mode). -/
theorem gzwa_closeW_noopC {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m m' : Mem} {os os' : OSState} {file : Val} {r : BitVec 32}
    (heff : OSLocalEffect m m' os os' [] (fun _ => False) (fun _ => False) (fun _ => False))
    (hstr : os'.strerrorBlk = os.strerrorBlk) (hbud : os'.readBudget = os.readBudget)
    (hlive : ∀ b, PtrBlock file = some b → (m.blocks b).isSome = true → (m'.blocks b).isSome = true) :
    GzwaCloseWPostC prog gEnv m0 os0 m os [file] (.int .i32 r) m' os' := by
  refine ⟨fun v owned file' hargs hInv hrdy => ?_, fun v owned file' hargs hInv hrdy => ?_⟩
  · simp only [List.cons.injEq, and_true] at hargs; subst hargs
    have hInv' := hInv.os_ro heff hstr
    have hc : v.closeGz file m' = v := by
      unfold ClientView.closeGz
      split
      · rename_i b hb
        rcases hrdy with rfl | ⟨_, gb, hpb, hhas⟩
        · simp [PtrBlock] at hb
        rw [hpb] at hb; cases hb
        obtain ⟨_, _, gw, _, _, _, _, _, _, _, _, hgb, hgwinv, _, _⟩ := hInv.lookup_gz hhas
        obtain ⟨blk, hblk, _⟩ := hgwinv.2.1
        have := hlive b hpb (by rw [← hgb, hblk]; rfl)
        cases hmb : m'.blocks b with
        | none => rw [hmb] at this; cases this
        | some _ => simp
      · rfl
    refine ⟨owned, v, ?_, hInv', C99.Proof.ownershipStep_same, OSLocalEffect.to_osStepPreserved heff,
      OSLocalEffect.to_framePreserved heff (fun b _ hna => ⟨touchesBlock_nil b, id, id,
        fun he => hna (Or.inr (Or.inr (Or.inr (Or.inl he)))), fun _ => hstr⟩) (fun _ _ _ h => h),
      OSLocalEffect.to_noHeapLeak heff (fun _ h => h.elim), hInv'.empty_owned,
      OSLocalEffect.to_stackPostPreserved_lib hInv.toLibGlobalsOk heff hstr
        (fun b _ _ _ => ⟨touchesBlock_nil b, id⟩), hbud⟩
    exact ⟨hc.symm, fun empty b hb => (hInv.empty_owned empty b hb).elim⟩
  · exact Or.inl ⟨heff, hstr, hbud⟩

end Zlib.Proof.GzwriteApi

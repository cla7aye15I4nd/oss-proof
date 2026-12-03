import Zlib.Proof.Gzwrite.Api.Inv2
import Zlib.Proof.Gzwrite.Api.Close.W2

/-! # `ZlibInv` with one write handle fewer, under the frozen `gzclose_w` effect (`Zlib.Proof.GzwriteApiCloseW7`)

`gzwa_zlibInv_remove_gzR`: as `gzwa_zlibInv_remove_gz`, but for the effect of `GzHandleEffW`: mutated and freed
blocks are the handle's own or fresh (`(m.blocks b).isNone`), and the `strerror` buffer may be replaced (the
streams are apart from the old one by `ZlibInv`'s `strerrorApart`; the new one is fresh). -/

namespace Zlib.Proof.GzwriteApi
open C99 Machine C99.Sem C99.Proof VCGen Zlib.Spec Zlib.Proof Zlib.Proof.GzlibCore Zlib.Proof.GzwriteWr
set_option maxRecDepth 200000

private theorem gzwa_some_none7 {α : Type} {o : Option α} (h1 : o.isSome = true) (h2 : o.isNone = true) : False := by
  cases o <;> simp at h1 h2

theorem gzwa_zlibInv_remove_gzR {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {v : ClientView} {owned : BlockSet} {m m' : Mem} {os os' : OSState}
    {mr : List (BlockId × Nat × Nat)} {mb al fr : BlockId → Prop} {gw : GzWitness}
    (hinv : ZlibInv prog gEnv m0 os0 v owned m os) (hhas : gw.gzBid ∈ v.gzFiles)
    (hgw : GzStateInv prog.tags gEnv m gw)
    (heff : OSLocalEffect m m' os os' mr mb al fr)
    (hmod : ∀ b, (TouchesBlock mr b ∨ mb b) → b ∈ gw.ownedList ∨ (m.blocks b).isNone = true)
    (hfr : ∀ b, fr b → b ∈ gw.ownedList ∨ (m.blocks b).isNone = true)
    (hgone : ∀ b ∈ gw.ownedList, m'.blocks b = none) :
    ∃ owned', (∀ b, owned' b → owned b) ∧
      (∀ b, owned b → m'.blocks b = none ∨ owned' b) ∧
      ZlibInv prog gEnv m0 os0 (v.closeGz (.ptr gw.gzBid 0) m') owned' m' os' := by
  have hc := hinv
  have hbase := hc.toBaseInv
  have hall := hc.toAllProps
  have hapart : GzwaStrerrorApart v os := hc.strerrorApart
  obtain ⟨streamWits, gzWits, gw0, hms, hmg, hnd_v, hnd_all, hown, hst, hgz, hgw_mem, hgw_bid, hgw0_inv, _,
    hfresh0⟩ := hinv.lookup_gz hhas
  have hgeq : gw0 = gw := gzWitness_eq_of_inv hgw_bid hgw0_inv hgw
  subst hgeq
  obtain ⟨l1, l2, rfl⟩ := List.append_of_mem hgw_mem
  have hlive_own : ∀ b, owned b → ∃ blk, m.blocks b = some blk ∧ blk.kind = .heap ∧ blk.perm = .rw :=
    fun b hb => (hc.owned_heap_not_m0 hb).1
  have hunt_live : ∀ b, (m.blocks b).isSome = true → b ∉ gw0.ownedList →
      ¬ TouchesBlock mr b ∧ ¬ mb b ∧ ¬ fr b := by
    intro b hs hng
    have key : b ∈ gw0.ownedList ∨ (m.blocks b).isNone = true → False := fun h =>
      h.elim hng (fun h' => gzwa_some_none7 hs h')
    exact ⟨fun ht => key (hmod b (Or.inl ht)), fun hm => key (hmod b (Or.inr hm)), fun hf => key (hfr b hf)⟩
  have hold : ∀ b, (b ∈ streamWits.flatMap (fun p => p.2.ownedList) ∨ b ∈ l1.flatMap GzWitness.ownedList ∨
      b ∈ gw0.ownedList ∨ b ∈ l2.flatMap GzWitness.ownedList) → owned b := by
    intro b hb; apply (hown b).mpr
    simp only [allOwnedList, List.flatMap_append, List.flatMap_cons, List.mem_append]; exact hb
  have hdisj_gw : ∀ x ∈ gw0.ownedList, x ∉ streamWits.flatMap (fun p => p.2.ownedList) ∧
      x ∉ l1.flatMap GzWitness.ownedList ∧ x ∉ l2.flatMap GzWitness.ownedList := by
    intro x hx; unfold allOwnedList at hnd_all; rw [List.flatMap_append, List.flatMap_cons] at hnd_all
    have ⟨_, hng, hdsg⟩ := List.nodup_append.mp hnd_all
    have ⟨_, hng2, hd12⟩ := List.nodup_append.mp hng
    have ⟨_, _, hdg2⟩ := List.nodup_append.mp hng2
    exact ⟨fun hs => hdsg x hs x (List.mem_append_right _ (List.mem_append_left _ hx)) rfl,
      fun h1 => hd12 x h1 x (List.mem_append_left _ hx) rfl,
      fun h2 => hdg2 x hx x h2 rfl⟩
  let owned' : BlockSet := fun b => b ∈ allOwnedList streamWits (l1 ++ l2)
  have hown'_sub : ∀ b, owned' b → owned b := by
    intro b hb
    simp only [owned', allOwnedList, List.flatMap_append, List.mem_append] at hb
    rcases hb with h | h | h
    · exact hold b (Or.inl h)
    · exact hold b (Or.inr (Or.inl h))
    · exact hold b (Or.inr (Or.inr (Or.inr h)))
  have hnd_all' : (allOwnedList streamWits (l1 ++ l2)).Nodup := by
    unfold allOwnedList at hnd_all ⊢
    simp only [List.flatMap_append, List.flatMap_cons] at hnd_all ⊢
    have := gzwa_nodup_replace (G' := []) hnd_all List.nodup_nil (fun x hx => absurd hx List.not_mem_nil)
    simpa using this
  have hbid_ne : ∀ g, (g ∈ l1 ∨ g ∈ l2) → g.gzBid ≠ gw0.gzBid := by
    intro g hg he
    have hg0 : gw0.gzBid ∈ gw0.ownedList := by simp [GzWitness.ownedList]
    have hgg : g.gzBid ∈ g.ownedList := by simp [GzWitness.ownedList]
    rw [he] at hgg
    rcases hg with hg | hg
    · exact (hdisj_gw _ hg0).2.1 (List.mem_flatMap.mpr ⟨g, hg, hgg⟩)
    · exact (hdisj_gw _ hg0).2.2 (List.mem_flatMap.mpr ⟨g, hg, hgg⟩)
  have hv' : v.closeGz (.ptr gw0.gzBid 0) m' = { v with gzFiles := v.gzFiles.filter (· != gw0.gzBid) } := by
    simp [ClientView.closeGz, PtrBlock, hgone gw0.gzBid (by simp [GzWitness.ownedList])]
  have hmg' : (l1 ++ l2).map GzWitness.gzBid = (v.closeGz (.ptr gw0.gzBid 0) m').gzFiles := by
    rw [hv', ← hmg]
    simp only [List.map_append, List.map_cons, List.filter_append, List.filter_cons, bne_self_eq_false,
      Bool.false_eq_true, ↓reduceIte]
    congr 1
    · symm; apply List.filter_eq_self.mpr
      intro x hx; obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hx
      simpa [bne_iff_ne] using hbid_ne g (Or.inl hg)
    · symm; apply List.filter_eq_self.mpr
      intro x hx; obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hx
      simpa [bne_iff_ne] using hbid_ne g (Or.inr hg)
  have hm0 : ∀ b, (m0.blocks b).isSome = true → b ≠ os0.errnoBlk →
      ¬ TouchesBlock mr b ∧ ¬ mb b ∧ ¬ fr b ∧
        (os.strerrorBlk = some b → os'.strerrorBlk = os.strerrorBlk) := by
    intro b hm0b hne
    have hng : b ∉ gw0.ownedList := fun h => gzwa_some_none7 hm0b (hfresh0 b h).1
    have hlive : (m.blocks b).isSome = true := by rw [hbase.roGlobals b hm0b hne]; exact hm0b
    obtain ⟨h1, h2, h3⟩ := hunt_live b hlive hng
    exact ⟨h1, h2, h3, fun hs => False.elim (gzwa_some_none7 hm0b (hc.strerrorValid hs).2.1)⟩
  have hS : ∀ b, owned b → b ∉ gw0.ownedList →
      ¬ TouchesBlock mr b ∧ ¬ mb b ∧ ¬ fr b ∧ b ≠ os.errnoBlk ∧
        (os.strerrorBlk = some b → os'.strerrorBlk = os.strerrorBlk) := fun b ho hng => by
    obtain ⟨blk, hb, _⟩ := hlive_own b ho
    obtain ⟨h1, h2, h3⟩ := hunt_live b (by simp [hb]) hng
    exact ⟨h1, h2, h3, by rw [hbase.errnoBlkEq]; exact (hc.owned_heap_not_m0 ho).2.2,
      fun hs => absurd ho (hc.strerrorValid hs).1⟩
  have hS_stream : ∀ p ∈ streamWits, ∀ b ∈ p.2.ownedList,
      ¬ TouchesBlock mr b ∧ ¬ mb b ∧ ¬ fr b ∧ b ≠ os.errnoBlk ∧
        (os.strerrorBlk = some b → os'.strerrorBlk = os.strerrorBlk) := fun p hp b hb =>
    hS b (hold b (Or.inl (List.mem_flatMap.mpr ⟨p, hp, hb⟩)))
      (fun hg => (hdisj_gw b hg).1 (List.mem_flatMap.mpr ⟨p, hp, hb⟩))
  have hS_gz : ∀ g, (g ∈ l1 ∨ g ∈ l2) → ∀ b ∈ g.ownedList,
      ¬ TouchesBlock mr b ∧ ¬ mb b ∧ ¬ fr b ∧ b ≠ os.errnoBlk ∧
        (os.strerrorBlk = some b → os'.strerrorBlk = os.strerrorBlk) := fun g hg b hb => by
    rcases hg with hg | hg
    · exact hS b (hold b (Or.inr (Or.inl (List.mem_flatMap.mpr ⟨g, hg, hb⟩))))
        (fun h => (hdisj_gw b h).2.1 (List.mem_flatMap.mpr ⟨g, hg, hb⟩))
    · exact hS b (hold b (Or.inr (Or.inr (Or.inr (List.mem_flatMap.mpr ⟨g, hg, hb⟩)))))
        (fun h => (hdisj_gw b h).2.2 (List.mem_flatMap.mpr ⟨g, hg, hb⟩))
  have hgz_mem : ∀ g, (g ∈ l1 ∨ g ∈ l2) → g ∈ l1 ++ gw0 :: l2 := fun g hg => by
    rcases hg with hg | hg
    · exact List.mem_append_left _ hg
    · exact List.mem_append_right _ (List.mem_cons_of_mem _ hg)
  have hsb : ∀ p ∈ streamWits,
      ¬ TouchesBlock mr p.1.1 ∧ ¬ mb p.1.1 ∧ ¬ fr p.1.1 ∧ p.1.1 ≠ os.errnoBlk ∧
        (os.strerrorBlk = some p.1.1 → os'.strerrorBlk = os.strerrorBlk) := fun p hp => by
    obtain ⟨hps, hpe⟩ := StreamStateInv.blk_active_ne_errno hc (hst p hp).1
    have hng : p.1.1 ∉ gw0.ownedList := fun h => (hst p hp).2.1 (hold p.1.1 (Or.inr (Or.inr (Or.inl h))))
    obtain ⟨h1, h2, h3⟩ := hunt_live p.1.1 hps hng
    have hpv : (p.1, p.2.kind) ∈ v.streams := by
      rw [← hms]; exact List.mem_map.mpr ⟨p, hp, rfl⟩
    exact ⟨h1, h2, h3, hpe, fun hs => False.elim (hapart p.1 p.2.kind hpv hs)⟩
  have hwin : ∀ p ∈ streamWits, ∀ ibw, p.2 = .inflateBack ibw →
      ¬ fr ibw.winBid ∧ (os.strerrorBlk = some ibw.winBid → os'.strerrorBlk = os.strerrorBlk) ∧
        ¬ owned' ibw.winBid := by
    intro p hp ibw heq
    have hib : InflateBackInv prog.tags m (.ptr p.1.1 p.1.2) ibw := by
      have h0 := (hst p hp).1
      rcases p with ⟨pb, pw⟩
      dsimp only at heq h0 ⊢; subst heq; exact h0
    obtain ⟨wb, wo, wblk, hwp, hwb, hwperm, _⟩ := hib.2.2.2.2.2.1
    cases hwp
    have hwno : ¬ owned ibw.winBid := (hst p hp).2.2 ibw heq
    refine ⟨fun hf => (hunt_live _ (by simp [hwb])
      (fun h => hwno (hold _ (Or.inr (Or.inr (Or.inl h)))))).2.2 hf, fun hs => ?_, fun h => hwno (hown'_sub _ h)⟩
    obtain ⟨_, _, _, sblk, hsb', _, hsp⟩ := hc.strerrorValid hs
    rw [hwb] at hsb'; cases hsb'; rw [hwperm] at hsp; cases hsp
  have hroGx : ∀ b blk, m.blocks b = some blk → blk.kind = .global → blk.perm = .ro →
      os.strerrorBlk ≠ some b → m'.blocks b = m.blocks b := by
    intro b blk hb hk hp hns
    have hng : b ∉ gw0.ownedList := fun h => by
      obtain ⟨blk', hb', hk', _⟩ := hgw0_inv.owned_heap b h
      rw [hb] at hb'; cases hb'; rw [hk] at hk'; cases hk'
    obtain ⟨h1, h2, h3⟩ := hunt_live b (by simp [hb]) hng
    have hne : b ≠ os.errnoBlk := fun he => by
      subst he; obtain ⟨eblk, heb, _, _, hep, _⟩ := hbase.errnoValid
      rw [hb] at heb; cases heb; rw [hp] at hep; cases hep
    exact OSLocalEffect.blocks_eq_of_isSome heff (by simp [hb]) h1 h2 h3 hne (fun hs => absurd hs hns)
  have hothers : (∀ p ∈ streamWits, StreamStateInv prog.tags gEnv m' p.1 p.2.kind p.2) ∧
      (∀ g, (g ∈ l1 ∨ g ∈ l2) → GzStateInv prog.tags gEnv m' g) := by
    have hpno : ∀ p ∈ streamWits, ¬ (p.1.1 ∈ p.2.ownedList) := fun p hp hm =>
      (hst p hp).2.1 ((hown p.1.1).mpr (mem_allOwnedList_of_stream hp hm))
    have hwin' : ∀ p ∈ streamWits, ∀ ibw, p.2 = .inflateBack ibw →
        ¬ fr ibw.winBid ∧ (os.strerrorBlk = some ibw.winBid → os'.strerrorBlk = os.strerrorBlk) :=
      fun p hp ibw heq => let h := hwin p hp ibw heq; ⟨h.1, h.2.1⟩
    cases hso : os.strerrorBlk with
    | none =>
      have hroG : ∀ b blk, m.blocks b = some blk → blk.kind = .global → blk.perm = .ro →
          m'.blocks b = m.blocks b := fun b blk hb hk hp => hroGx b blk hb hk hp (by rw [hso]; simp)
      exact ⟨fun p hp => LocalEffect_to_ZlibInv_untouched_stream heff (hst p hp).1 (hpno p hp) (hsb p hp)
          (hS_stream p hp) hroG (hwin' p hp),
        fun g hg => LocalEffect_to_ZlibInv_untouched_gz heff (hgz g (hgz_mem g hg)) (hS_gz g hg) hroG⟩
    | some x =>
      have hroG : ∀ b blk, m.blocks b = some blk → blk.kind = .global → blk.perm = .ro → b ≠ x →
          m'.blocks b = m.blocks b := fun b blk hb hk hp hne =>
        hroGx b blk hb hk hp (by rw [hso]; exact fun h => hne (Option.some.inj h).symm)
      have hx0 : (m0.blocks x).isNone = true := (hc.strerrorValid hso).2.1
      have hxl : ∀ b, gEnv.lookup "lenfix" = some (b, codeConstTy.array (some 512)) → b ≠ x := by
        intro b hl he; subst he
        obtain ⟨b', blk, hlu, hm0b, _⟩ := hall.lenfix_prop
        rw [hlu] at hl; cases hl; rw [hm0b] at hx0; cases hx0
      have hxd : ∀ b, gEnv.lookup "distfix" = some (b, codeConstTy.array (some 32)) → b ≠ x := by
        intro b hl he; subst he
        obtain ⟨b', blk, hlu, hm0b, _⟩ := hall.distfix_prop
        rw [hlu] at hl; cases hl; rw [hm0b] at hx0; cases hx0
      refine ⟨fun p hp => gzwa_stream_untouched_x heff (hst p hp).1 (hpno p hp) (hsb p hp)
          (hS_stream p hp) hroG hxl hxd (hwin' p hp), fun g hg => ?_⟩
      have hgv : g.gzBid ∈ v.gzFiles := by rw [← hmg]; exact List.mem_map_of_mem (hgz_mem g hg)
      refine gzwa_gz_congr_x (fun b hb => ?_) hroG hxl hxd
        (fun size hsz hpos hmode mb' hm => (hc.gzMsgSafe g.gzBid hgv) size hsz hpos hmode x hso mb' hm)
        (hgz g (hgz_mem g hg))
      obtain ⟨blk, hbm, _, _⟩ := (hgz g (hgz_mem g hg)).owned_heap b hb
      obtain ⟨h1, h2, h3, h4, h5⟩ := hS_gz g hg b hb
      exact OSLocalEffect.blocks_eq_of_isSome heff (by simp [hbm]) h1 h2 h3 h4 h5
  have hgb_eq : ∀ g, (g ∈ l1 ∨ g ∈ l2) → m'.blocks g.gzBid = m.blocks g.gzBid := by
    intro g hg
    have hgI := hgz g (hgz_mem g hg)
    obtain ⟨blk, hbm, _, _⟩ := hgI.owned_heap g.gzBid (by simp [GzWitness.ownedList])
    obtain ⟨h1, h2, h3, h4, h5⟩ := hS_gz g hg g.gzBid (by simp [GzWitness.ownedList])
    exact OSLocalEffect.blocks_eq_of_isSome heff (by simp [hbm]) h1 h2 h3 h4 h5
  have hsafe_other : ∀ g, (g ∈ l1 ∨ g ∈ l2) → GzStrmMsgSafe prog.tags m' os' g.gzBid := by
    intro g hg
    have hgv : g.gzBid ∈ v.gzFiles := by rw [← hmg]; exact List.mem_map_of_mem (hgz_mem g hg)
    have hgI := hgz g (hgz_mem g hg)
    have hgb := hgb_eq g hg
    rcases heff.2.2.2.1 with hstr | ⟨bid, nblk, hs', hbn, _⟩
    · exact (hc.gzMsgSafe g.gzBid hgv).congr_block hgb hstr
    · intro size hsz hpos hmode old hold' mb' hm heq
      rw [hs'] at hold'; cases hold'; subst heq
      rw [readNatField?_congr_block prog.tags hgb] at hsz
      rw [readIntField?_congr_block prog.tags hgb] at hmode
      rw [readField?_congr_block prog.tags hgb] at hm
      have := gzwa_msg_live hgI hsz hpos hmode hm
      rw [hbn] at this; cases this
  have hrest_other : ∀ g, (g ∈ l1 ∨ g ∈ l2) → GzRest prog.tags m' g.gzBid := by
    intro g hg
    have hgv : g.gzBid ∈ v.gzFiles := by rw [← hmg]; exact List.mem_map_of_mem (hgz_mem g hg)
    exact (hc.gzRest g.gzBid hgv).congr_block (hgb_eq g hg)
  have retained : ∀ b, owned b → m'.blocks b = none ∨ owned' b := by
    intro b hb
    have old := (hown b).mp hb
    simp only [allOwnedList, List.flatMap_append, List.flatMap_cons, List.mem_append] at old
    simp only [owned', allOwnedList, List.flatMap_append, List.mem_append]
    rcases old with hs | hl | ht | hr
    · exact Or.inr (Or.inl hs)
    · exact Or.inr (Or.inr (Or.inl hl))
    · exact Or.inl (hgone _ ht)
    · exact Or.inr (Or.inr (Or.inr hr))
  refine ⟨owned', hown'_sub, retained, ?_⟩
  refine OSLocalEffect_to_ZlibInv hc heff hm0 streamWits (l1 ++ l2) (by rw [hms, hv']) hmg'
    (by rw [hv']; exact hnd_v) hnd_all' (fun _ => Iff.rfl) (fun p hp => ⟨hothers.1 p hp, ?_, ?_⟩)
    (fun g hg => hothers.2 g (List.mem_append.mp hg)) (fun g hg => hsafe_other g (List.mem_append.mp hg))
    (fun g hg => hrest_other g (List.mem_append.mp hg)) (noNewStreams (by rw [hv']; exact fun _ h => h))
    (Or.inl (by
      have herrS : (m.blocks os.errnoBlk).isSome = true := by
        obtain ⟨eblk, heb, _⟩ := hbase.errnoValid; rw [heb]; rfl
      have hng : os.errnoBlk ∉ gw0.ownedList := fun h =>
        (hc.owned_heap_not_m0 (hold _ (Or.inr (Or.inr (Or.inl h))))).2.2 hbase.errnoBlkEq
      exact ⟨(hunt_live _ herrS hng).1, (hunt_live _ herrS hng).2.1⟩))
  · exact fun ho => (hst p hp).2.1 (hown'_sub _ ho)
  · exact fun ibw heq => (hwin p hp ibw heq).2.2

/-- `StackPostPreserved` across a library effect that may replace the (global) `strerror` buffer. -/
theorem gzwa_stackPost_libR {prog : Prog} {gEnv : Env} {m0 m m' : Mem} {os0 os os' : OSState}
    {v : ClientView} {owned : BlockSet}
    {mr : List (BlockId × Nat × Nat)} {mb a f : BlockId → Prop}
    (hInv : ZlibInv prog gEnv m0 os0 v owned m os) (heff : OSLocalEffect m m' os os' mr mb a f)
    (hno_stk : ∀ b blk, m.blocks b = some blk → blk.kind = .stack → ¬ TouchesBlock mr b ∧ ¬ mb b) :
    StackPostPreserved m m' (fun _ => False) :=
  ⟨heff.1, fun b blk hb hk => by
    obtain ⟨hnt, hnm⟩ := hno_stk b blk hb hk
    have hnf : ¬ f b := fun hf => by
      obtain ⟨fblk, hfb, hfk, _⟩ := heff.2.2.2.2.2.2.2.1 b hf; rw [hb] at hfb; cases hfb; rw [hk] at hfk; cases hfk
    have hne : b ≠ os.errnoBlk := fun heq => by
      subst heq; obtain ⟨_, heb, _, _, _, hek⟩ := hInv.toLibGlobalsOk.2.2.errnoValid
      rw [heb] at hb; cases hb; rw [hek] at hk; cases hk
    have heq := heff.2.2.2.2.1 b (by simp [hb]) hnt hnm hnf hne (fun hs => by
      obtain ⟨_, _, _, sblk, hsb', hsk, _⟩ := hInv.strerrorValid hs
      rw [hb] at hsb'; cases hsb'; rw [hk] at hsk; cases hsk)
    exact ⟨fun _ => heq.trans hb, blk, heq.trans hb, hk⟩⟩

/-- **The frozen `gzclose_w` post from the frozen effect** (`GzHandleEffW`). -/
theorem gzwa_closeW_finalR {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m m' : Mem} {os os' : OSState} {gw : GzWitness} {r : BitVec 32}
    (hgw : GzStateInv prog.tags gEnv m gw)
    (hmode : readIntField? prog.tags m (.ptr gw.gzBid 0) "gz_state" "mode" = some 31153)
    (E : GzHandleEffW gw m m' os os') (hgone : ∀ b ∈ gw.ownedList, m'.blocks b = none) :
    FrozenGzCloseWPost prog gEnv m0 os0 m os [.ptr gw.gzBid 0] (.int .i32 r) m' os' := by
  have E0 := E
  obtain ⟨mr, mb, al, fr, heff, hmod, hfr, hal, hbud⟩ := E
  refine ⟨fun v owned file hargs hInv hrdy => ?_, fun v owned file hargs hInv hrdy => ?_⟩
  all_goals
    simp only [List.cons.injEq, and_true] at hargs
    subst hargs
  · rcases hrdy with hc | ⟨_, gb, hpb, hhas⟩
    · cases hc
    simp only [PtrBlock, Option.some.injEq] at hpb
    subst hpb
    obtain ⟨owned', hsub, retained, hInv'⟩ := gzwa_zlibInv_remove_gzR hInv hhas hgw heff hmod hfr hgone
    have hgo : ∀ b ∈ gw.ownedList, owned b := by
      obtain ⟨_, _, gw0, _, _, _, _, _, _, _, _, hb0, hi0, ho0, _⟩ := hInv.lookup_gz hhas
      have e : gw0 = gw := gzWitness_eq_of_inv hb0 hi0 hgw
      subst e; exact ho0
    have hkey : ∀ b, (m.blocks b).isSome = true → b ∈ gw.ownedList ∨ (m.blocks b).isNone = true →
        b ∈ gw.ownedList := fun b hs h => h.elim id (fun hn => by cases hm : m.blocks b <;> simp_all)
    refine ⟨owned', v.closeGz (.ptr gw.gzBid 0) m', ?_, hInv', ⟨fun b hb => Or.inl (hsub b hb), retained⟩,
      OSLocalEffect.to_osStepPreserved heff, ?_, OSLocalEffect.to_noHeapLeak heff (fun b ha => (hal b ha).elim),
      hInv'.empty_owned, gzwa_stackPost_libR hInv heff
        (fun b blk hb hk => ⟨fun ht => ?_, fun hm => ?_⟩), hbud⟩
    · exact ⟨rfl, fun empty b hb => (retained b hb).resolve_right (hInv'.empty_owned empty b)⟩
    · refine OSLocalEffect.to_framePreserved heff (fun b hs hna => ⟨fun ht => hna (Or.inl (hgo b
          (hkey b hs (hmod b (Or.inl ht))))),
        fun hm => hna (Or.inl (hgo b (hkey b hs (hmod b (Or.inr hm))))),
        fun hf => hna (Or.inl (hgo b (hkey b hs (hfr b hf)))),
        fun he => hna (Or.inr (Or.inr (Or.inr (Or.inl he)))),
        fun hs' => (hna (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hs')))))).elim⟩)
        (fun b _ _ ha => hal b ha)
    · obtain ⟨_, hhb, hhk, _⟩ := (hInv.owned_heap_not_m0 (hgo b (hkey b (by simp [hb]) (hmod b (Or.inl ht))))).1
      rw [hb] at hhb; cases hhb; rw [hk] at hhk; cases hhk
    · obtain ⟨_, hhb, hhk, _⟩ := (hInv.owned_heap_not_m0 (hgo b (hkey b (by simp [hb]) (hmod b (Or.inr hm))))).1
      rw [hb] at hhb; cases hhb; rw [hk] at hhk; cases hhk
  · exact Or.inr ⟨gw, rfl, hgw, hmode, E0, hgone⟩

end Zlib.Proof.GzwriteApi

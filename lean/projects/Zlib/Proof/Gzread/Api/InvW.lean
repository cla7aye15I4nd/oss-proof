import Zlib.Proof.Gzread.Api.WLem
import Zlib.Proof.Gzread.Base

/-! # `ZlibInv` across a `GZ_READ` step that also writes caller-owned blocks (`Zlib.Proof.GzreadApiInvW`)

`gzra_invStepW_of_apart`: `GzreadApi.gzra_invStep_of_apart` generalised to a step
`FrozenGzReadStepPost m os gw U m' os' gw'` whose extra write set `U` holds only live writable blocks
that are not library-owned and are not registered `z_stream` blocks (for a public function whose `modSet`
contains the buffer and whose first parameter is not a `z_stream *`, the latter is the `ContractSafe`
stream premise).  The read-only globals of `m0` and the current `strerror` buffer are excluded by
`U ⊆ rw`.  `gzra_safe_of_bodyW`: `ContractSafe` of a public read function from its body VC against
`GzraPreW` / `GzraPostW`, which locate the handle at argument `fi` and the buffer at argument `bi`.
This leaf does not depend on the `gz_read` proof files. -/

namespace Zlib.Proof.GzreadApi
open C99 Machine C99.Sem C99.Proof VCGen Zlib.Spec Zlib.Proof Zlib.Proof.GzlibCore
set_option maxRecDepth 200000

private theorem gzraW_some_none {α : Type} {o : Option α} (h1 : o.isSome = true) (h2 : o.isNone = true) : False := by
  cases o <;> simp at h1 h2

/-- The read-side rest clause at exit, given it at entry, for the handle at argument `fi`. -/
def GzraRestImp (fi : Nat) (tags : TypeEnv) (m : Mem) (args : List Val) (m' : Mem) : Prop :=
  ∀ gb, args[fi]? = some (.ptr gb 0) → GzReadRest tags m gb → GzReadRest tags m' gb

theorem GzraRestImp.congr_post {fi : Nat} {tags : TypeEnv} {m m1 m2 : Mem} {args : List Val}
    (hblks : ∀ b, m2.blocks b = m1.blocks b) (h : GzraRestImp fi tags m args m1) : GzraRestImp fi tags m args m2 :=
  fun gb hg hr => (h gb hg hr).congr_block (hblks gb)

theorem gzra_invStepW_of_apart {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {v : ClientView} {owned : BlockSet} {m : Mem} {os : OSState} {m' : Mem} {os' : OSState} {gw gw' : GzWitness} {U : BlockSet}
    (hinv : ZlibInv prog gEnv m0 os0 v owned m os) (hhas : gw.gzBid ∈ v.gzFiles)
    (hgw : GzStateInv prog.tags gEnv m gw) (hapart : StreamsApartStrerror v os)
    (hU_own : ∀ b, U b → ¬ owned b) (hU_rw : ∀ b, U b → ∃ blk, m.blocks b = some blk ∧ blk.perm = .rw)
    (hU_str : ∀ key k, U key.1 → (key, k) ∉ v.streams)
    (F : FrozenGzReadStepPost prog gEnv m0 os0 m os gw U m' os' gw')
    (hinv' : GzStateInv prog.tags gEnv m' gw')
    (hrr : GzReadRest prog.tags m' gw'.gzBid) (hU_err : ∀ b, U b → b ≠ os.errnoBlk) :
    ∃ owned' : BlockSet, OwnershipStep m m' owned owned' ∧ (∀ b ∈ gw'.ownedList, owned' b) ∧
      ZlibInv prog gEnv m0 os0 v owned' m' os' := by
  have hc := hinv
  have hbase := hc.toBaseInv
  have hall := hc.toAllProps
  obtain ⟨streamWits, gzWits, gw0, hms, hmg, hnd_v, hnd_all, hown, hst, hgz, hgw_mem, hgw_bid, hgw0_inv, _,
    hfresh0⟩ := hinv.lookup_gz hhas
  have hgeq : gw0 = gw := gzWitness_eq_of_inv hgw_bid hgw0_inv hgw
  subst hgeq
  obtain ⟨P, mr, mb, heff, hbnd0⟩ := F
  obtain ⟨_, _, hbid', _, _, hmd', hfresh', hnew, _, _, _, _, _, hmsg'⟩ := P
  have hbnd : ∀ b, (TouchesBlock mr b ∨ mb b) → b ∈ gw0.ownedList ∨ b ∈ gw'.ownedList ∨ U b := hbnd0
  obtain ⟨l1, l2, rfl⟩ := List.append_of_mem hgw_mem
  -- basic facts
  have hlive_own : ∀ b, owned b → ∃ blk, m.blocks b = some blk ∧ blk.kind = .heap ∧ blk.perm = .rw :=
    fun b hb => (hc.owned_heap_not_m0 hb).1
  have hnew_none : ∀ b ∈ gw'.ownedList, b ∉ gw0.ownedList → m.blocks b = none := fun b hb hnb => by
    have := hnew b hb hnb
    cases h : m.blocks b with
    | none => rfl
    | some _ => rw [h] at this; cases this
  have hunt_live : ∀ b, (m.blocks b).isSome = true → b ∉ gw0.ownedList → ¬ U b →
      ¬ TouchesBlock mr b ∧ ¬ mb b ∧ ¬ (b ∈ gw0.ownedList ∧ b ∉ gw'.ownedList) := by
    intro b hs hng hnu
    have key : b ∈ gw0.ownedList ∨ b ∈ gw'.ownedList ∨ U b → False := fun h =>
      h.elim hng (fun h' => h'.elim (fun h' => by rw [hnew_none b h' hng] at hs; cases hs) hnu)
    exact ⟨fun ht => key (hbnd b (Or.inl ht)), fun hm => key (hbnd b (Or.inr hm)), fun hf => hng hf.1⟩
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
  let owned' : BlockSet := fun b => b ∈ allOwnedList streamWits (l1 ++ gw' :: l2)
  have hown'_cases : ∀ b, owned' b → owned b ∨ (b ∈ gw'.ownedList ∧ b ∉ gw0.ownedList) := by
    intro b hb
    simp only [owned', allOwnedList, List.flatMap_append, List.flatMap_cons, List.mem_append] at hb
    by_cases hg : b ∈ gw0.ownedList
    · exact Or.inl (hold b (Or.inr (Or.inr (Or.inl hg))))
    rcases hb with h | h | h | h
    · exact Or.inl (hold b (Or.inl h))
    · exact Or.inl (hold b (Or.inr (Or.inl h)))
    · exact Or.inr ⟨h, hg⟩
    · exact Or.inl (hold b (Or.inr (Or.inr (Or.inr h))))
  have hnot_own' : ∀ b, (m.blocks b).isSome = true → ¬ owned b → ¬ owned' b := fun b hs hno ho =>
    (hown'_cases b ho).elim hno (fun ⟨h1, h2⟩ => by rw [hnew_none b h1 h2] at hs; cases hs)
  have hgw'_own : ∀ b ∈ gw'.ownedList, owned' b := fun b hb => by
    simp only [owned', allOwnedList, List.flatMap_append, List.flatMap_cons, List.mem_append]
    exact Or.inr (Or.inr (Or.inl hb))
  have hfreshO : OwnedFresh m owned owned' := fun b hb =>
    (hown'_cases b hb).imp id (fun ⟨h1, h2⟩ => hnew b h1 h2)
  have hnd_all' : (allOwnedList streamWits (l1 ++ gw' :: l2)).Nodup := by
    unfold allOwnedList at hnd_all ⊢
    simp only [List.flatMap_append, List.flatMap_cons] at hnd_all ⊢
    refine gzraW_nodup_replace hnd_all hinv'.1 (fun x hx hnx => ?_)
    have hno : ¬ owned x := fun ho => by
      obtain ⟨blk, hb, _⟩ := hlive_own x ho; rw [hnew_none x hx hnx] at hb; cases hb
    exact ⟨fun h => hno (hold x (Or.inl h)), fun h => hno (hold x (Or.inr (Or.inl h))),
      fun h => hno (hold x (Or.inr (Or.inr (Or.inr h))))⟩
  have hmg' : (l1 ++ gw' :: l2).map GzWitness.gzBid = v.gzFiles := by
    simp only [List.map_append, List.map_cons, hbid']; simpa [List.map_append, List.map_cons] using hmg
  have hm0 : ∀ b, (m0.blocks b).isSome = true → b ≠ os0.errnoBlk →
      ¬ TouchesBlock mr b ∧ ¬ mb b ∧ ¬ (b ∈ gw0.ownedList ∧ b ∉ gw'.ownedList) ∧
        (os.strerrorBlk = some b → os'.strerrorBlk = os.strerrorBlk) := by
    intro b hm0b hne0
    have hnu : ¬ U b := fun hu => by
      obtain ⟨blk, hbk, hpk⟩ := hU_rw b hu
      have heq := hbase.roGlobals b hm0b hne0
      obtain ⟨blk0, hb0⟩ := Option.isSome_iff_exists.mp hm0b
      have hro := (hc.2.2.1 b blk0 hb0 hne0).1
      rw [heq, hb0] at hbk; cases hbk; rw [hpk] at hro; cases hro
    have hng : b ∉ gw0.ownedList := fun h => gzraW_some_none hm0b (hfresh0 b h).1
    have hng' : b ∉ gw'.ownedList := fun h => gzraW_some_none hm0b (hfresh' b h).1
    exact ⟨fun ht => (hbnd b (Or.inl ht)).elim hng (fun h => h.elim hng' hnu),
      fun hm => (hbnd b (Or.inr hm)).elim hng (fun h => h.elim hng' hnu),
      fun hf => hng hf.1, fun hs => False.elim (gzraW_some_none hm0b (hc.strerrorValid hs).2.1)⟩
  -- untouched blocks owned by the other witnesses
  have hS : ∀ b, owned b → b ∉ gw0.ownedList →
      ¬ TouchesBlock mr b ∧ ¬ mb b ∧ ¬ (b ∈ gw0.ownedList ∧ b ∉ gw'.ownedList) ∧ b ≠ os.errnoBlk ∧
        (os.strerrorBlk = some b → os'.strerrorBlk = os.strerrorBlk) := fun b ho hng => by
    obtain ⟨blk, hb, _⟩ := hlive_own b ho
    obtain ⟨h1, h2, h3⟩ := hunt_live b (by simp [hb]) hng (fun hu => hU_own b hu ho)
    exact ⟨h1, h2, h3, by rw [hbase.errnoBlkEq]; exact (hc.owned_heap_not_m0 ho).2.2,
      fun hs => absurd ho (hc.strerrorValid hs).1⟩
  have hS_stream : ∀ p ∈ streamWits, ∀ b ∈ p.2.ownedList,
      ¬ TouchesBlock mr b ∧ ¬ mb b ∧ ¬ (b ∈ gw0.ownedList ∧ b ∉ gw'.ownedList) ∧ b ≠ os.errnoBlk ∧
        (os.strerrorBlk = some b → os'.strerrorBlk = os.strerrorBlk) := fun p hp b hb =>
    hS b (hold b (Or.inl (List.mem_flatMap.mpr ⟨p, hp, hb⟩)))
      (fun hg => (hdisj_gw b hg).1 (List.mem_flatMap.mpr ⟨p, hp, hb⟩))
  have hS_gz : ∀ g, (g ∈ l1 ∨ g ∈ l2) → ∀ b ∈ g.ownedList,
      ¬ TouchesBlock mr b ∧ ¬ mb b ∧ ¬ (b ∈ gw0.ownedList ∧ b ∉ gw'.ownedList) ∧ b ≠ os.errnoBlk ∧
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
  -- the stream cell and inflateBack window of an untouched stream
  have hsb : ∀ p ∈ streamWits,
      ¬ TouchesBlock mr p.1.1 ∧ ¬ mb p.1.1 ∧ ¬ (p.1.1 ∈ gw0.ownedList ∧ p.1.1 ∉ gw'.ownedList) ∧ p.1.1 ≠ os.errnoBlk ∧
        (os.strerrorBlk = some p.1.1 → os'.strerrorBlk = os.strerrorBlk) := fun p hp => by
    obtain ⟨hps, hpe⟩ := StreamStateInv.blk_active_ne_errno hc (hst p hp).1
    have hng : p.1.1 ∉ gw0.ownedList := fun h => (hst p hp).2.1 (hold p.1.1 (Or.inr (Or.inr (Or.inl h))))
    have hpv : (p.1, p.2.kind) ∈ v.streams := by
      rw [← hms]; exact List.mem_map.mpr ⟨p, hp, rfl⟩
    obtain ⟨h1, h2, h3⟩ := hunt_live p.1.1 hps hng (fun hu => hU_str p.1 p.2.kind hu hpv)
    exact ⟨h1, h2, h3, hpe, fun hs => False.elim (hapart p.1 p.2.kind hpv hs)⟩
  have hwin : ∀ p ∈ streamWits, ∀ ibw, p.2 = .inflateBack ibw →
      (m.blocks ibw.winBid).isSome = true ∧ ¬ (ibw.winBid ∈ gw0.ownedList ∧ ibw.winBid ∉ gw'.ownedList) ∧
        (os.strerrorBlk = some ibw.winBid → os'.strerrorBlk = os.strerrorBlk) ∧ ¬ owned' ibw.winBid := by
    intro p hp ibw heq
    have hib : InflateBackInv prog.tags m (.ptr p.1.1 p.1.2) ibw := by
      have h0 := (hst p hp).1
      rcases p with ⟨key, pw⟩
      dsimp only at heq h0 ⊢; subst heq; exact h0
    obtain ⟨wb, wo, wblk, hwp, hwb, hwperm, _⟩ := hib.2.2.2.2.2.1
    cases hwp
    have hwno : ¬ owned ibw.winBid := (hst p hp).2.2 ibw heq
    refine ⟨by simp [hwb], fun hf => hwno (hold _ (Or.inr (Or.inr (Or.inl hf.1)))), fun hs => ?_,
      hnot_own' _ (by simp [hwb]) hwno⟩
    obtain ⟨_, _, _, sblk, hsb', _, hsp⟩ := hc.strerrorValid hs
    rw [hwb] at hsb'; cases hsb'; rw [hwperm] at hsp; cases hsp
  -- read-only globals other than the current `strerror` buffer are unchanged
  have hroGx : ∀ b blk, m.blocks b = some blk → blk.kind = .global → blk.perm = .ro →
      os.strerrorBlk ≠ some b → m'.blocks b = m.blocks b := by
    intro b blk hb hk hp hns
    have hng : b ∉ gw0.ownedList := fun h => by
      obtain ⟨blk', hb', hk', _⟩ := hgw0_inv.owned_heap b h
      rw [hb] at hb'; cases hb'; rw [hk] at hk'; cases hk'
    obtain ⟨h1, h2, h3⟩ := hunt_live b (by simp [hb]) hng (fun hu => by
      obtain ⟨blk', hb', hp'⟩ := hU_rw b hu; rw [hb] at hb'; cases hb'; rw [hp] at hp'; cases hp')
    have hne : b ≠ os.errnoBlk := fun he => by
      subst he; obtain ⟨eblk, heb, _, _, hep, _⟩ := hbase.errnoValid
      rw [hb] at heb; cases heb; rw [hp] at hep; cases hep
    exact OSLocalEffect.blocks_eq_of_isSome heff (by simp [hb]) h1 h2 h3 hne (fun hs => absurd hs hns)
  -- the other witnesses' invariants
  have hothers : (∀ p ∈ streamWits, StreamStateInv prog.tags gEnv m' p.1 p.2.kind p.2) ∧
      (∀ g, (g ∈ l1 ∨ g ∈ l2) → GzStateInv prog.tags gEnv m' g) := by
    have hpno : ∀ p ∈ streamWits, ¬ (p.1.1 ∈ p.2.ownedList) := fun p hp hm =>
      (hst p hp).2.1 ((hown p.1.1).mpr (mem_allOwnedList_of_stream hp hm))
    have hwin' : ∀ p ∈ streamWits, ∀ ibw, p.2 = .inflateBack ibw →
        ¬ (ibw.winBid ∈ gw0.ownedList ∧ ibw.winBid ∉ gw'.ownedList) ∧
          (os.strerrorBlk = some ibw.winBid → os'.strerrorBlk = os.strerrorBlk) := fun p hp ibw heq =>
      let h := hwin p hp ibw heq; ⟨h.2.1, h.2.2.1⟩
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
      refine ⟨fun p hp => gzraW_stream_untouched_x heff (hst p hp).1 (hpno p hp) (hsb p hp)
          (hS_stream p hp) hroG hxl hxd (hwin' p hp), fun g hg => ?_⟩
      have hgv : g.gzBid ∈ v.gzFiles := by rw [← hmg]; exact List.mem_map_of_mem (hgz_mem g hg)
      refine gzraW_gz_congr_x (fun b hb => ?_) hroG hxl hxd
        (fun size hsz hpos hmode mb' hm => (hc.gzMsgSafe g.gzBid hgv) size hsz hpos hmode x hso mb' hm)
        (hgz g (hgz_mem g hg))
      obtain ⟨blk, hbm, _, _⟩ := (hgz g (hgz_mem g hg)).owned_heap b hb
      obtain ⟨h1, h2, h3, h4, h5⟩ := hS_gz g hg b hb
      exact OSLocalEffect.blocks_eq_of_isSome heff (by simp [hbm]) h1 h2 h3 h4 h5
  -- `GzStrmMsgSafe` of the other handles
  have hsafe_other : ∀ g, (g ∈ l1 ∨ g ∈ l2) → GzStrmMsgSafe prog.tags m' os' g.gzBid := by
    intro g hg
    have hgv : g.gzBid ∈ v.gzFiles := by rw [← hmg]; exact List.mem_map_of_mem (hgz_mem g hg)
    have hgI := hgz g (hgz_mem g hg)
    have hgb : m'.blocks g.gzBid = m.blocks g.gzBid := by
      obtain ⟨blk, hbm, _, _⟩ := hgI.owned_heap g.gzBid (by simp [GzWitness.ownedList])
      obtain ⟨h1, h2, h3, h4, h5⟩ := hS_gz g hg g.gzBid (by simp [GzWitness.ownedList])
      exact OSLocalEffect.blocks_eq_of_isSome heff (by simp [hbm]) h1 h2 h3 h4 h5
    rcases heff.2.2.2.1 with hstr | ⟨bid, nblk, hs', hbn, _⟩
    · exact (hc.gzMsgSafe g.gzBid hgv).congr_block hgb hstr
    · intro size hsz hpos hmode old hold' mb' hm heq
      rw [hs'] at hold'; cases hold'; subst heq
      rw [readNatField?_congr_block prog.tags hgb] at hsz
      rw [readIntField?_congr_block prog.tags hgb] at hmode
      rw [readField?_congr_block prog.tags hgb] at hm
      have := gzraW_msg_live hgI hsz hpos hmode hm
      rw [hbn] at this; cases this
  have hrest_other : ∀ g, (g ∈ l1 ∨ g ∈ l2) → GzRest prog.tags m' g.gzBid := by
    intro g hg
    have hgI := hgz g (hgz_mem g hg)
    have hgb : m'.blocks g.gzBid = m.blocks g.gzBid := by
      obtain ⟨blk, hbm, _, _⟩ := hgI.owned_heap g.gzBid (by simp [GzWitness.ownedList])
      obtain ⟨h1, h2, h3, h4, h5⟩ := hS_gz g hg g.gzBid (by simp [GzWitness.ownedList])
      exact OSLocalEffect.blocks_eq_of_isSome heff (by simp [hbm]) h1 h2 h3 h4 h5
    exact hc.gzRest_of_blocks hmg (hgz_mem g hg) hgb
  refine ⟨owned', ⟨hfreshO, fun b hb => owned_after_gz_step heff ((hown b).mp hb)⟩, hgw'_own, ?_⟩
  refine OSLocalEffect_to_ZlibInv hc heff hm0 streamWits (l1 ++ gw' :: l2) hms hmg' hnd_v hnd_all'
    (fun _ => Iff.rfl) (fun p hp => ⟨hothers.1 p hp, ?_, ?_⟩) (fun g hg => ?_) (fun g hg => ?_) (fun g hg => ?_)
    (noNewStreams (fun _ h => h))
    (Or.inl (by
      have herrS : (m.blocks os.errnoBlk).isSome = true := by
        obtain ⟨eblk, heb, _⟩ := hbase.errnoValid; rw [heb]; rfl
      have hng : os.errnoBlk ∉ gw0.ownedList := fun h =>
        (hc.owned_heap_not_m0 (hold _ (Or.inr (Or.inr (Or.inl h))))).2.2 hbase.errnoBlkEq
      exact ⟨(hunt_live _ herrS hng (fun hu => hU_err _ hu rfl)).1,
        (hunt_live _ herrS hng (fun hu => hU_err _ hu rfl)).2.1⟩))
  · obtain ⟨hps, _⟩ := StreamStateInv.blk_active_ne_errno hc (hst p hp).1
    exact hnot_own' p.1.1 hps (hst p hp).2.1
  · exact fun ibw heq => (hwin p hp ibw heq).2.2.2
  · rcases List.mem_append.mp hg with h1 | h2
    · exact hothers.2 g (Or.inl h1)
    · rcases List.mem_cons.mp h2 with rfl | h2
      · exact hinv'
      · exact hothers.2 g (Or.inr h2)
  · rcases List.mem_append.mp hg with h1 | h2
    · exact hsafe_other g (Or.inl h1)
    · rcases List.mem_cons.mp h2 with rfl | h2
      · exact hmsg'
      · exact hsafe_other g (Or.inr h2)
  · rcases List.mem_append.mp hg with h1 | h2
    · exact hrest_other g (Or.inl h1)
    · rcases List.mem_cons.mp h2 with rfl | h2
      · exact ⟨GzWriteRest.of_mode_read hmd', hrr⟩
      · exact hrest_other g (Or.inr h2)

/-- The caller-buffer write set: the block of argument `bi`, when it is live and writable in `m`. -/
def gzraBufSet (m : Mem) (args : List Val) (bi : Nat) : BlockSet := fun b =>
  (args[bi]?).bind PtrBlock = some b ∧ ∃ blk, m.blocks b = some blk ∧ blk.perm = .rw

/-- A buffer argument is not the `errno` block (the `ContractSafe` argument premise). -/
theorem gzraBufSet_ne_errno {m : Mem} {os : OSState} {args : List Val} {bi : Nat}
    (hdo : ∀ a ∈ args, DisjointFrom a (fun b => b = os.errnoBlk ∨ os.strerrorBlk = some b)) :
    ∀ b, gzraBufSet m args bi b → b ≠ os.errnoBlk := by
  intro b ⟨hb, _⟩ he
  cases ha : args[bi]? with
  | none => rw [ha] at hb; cases hb
  | some a =>
    rw [ha] at hb
    obtain ⟨h1, h2⟩ := List.getElem?_eq_some_iff.mp ha
    exact hdo a (h2 ▸ List.getElem_mem h1) b hb (Or.inl he)

/-- Body precondition of a public read function with the handle at argument `fi` and an extra
caller fact `extra` (e.g. writability of the buffer, from the contract's `requires`). -/
def GzraPreW (extra : Mem → List Val → Prop) (fi : Nat) (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (m : Mem) (os : OSState) (args : List Val) : Prop :=
  LibGlobalsOk prog gEnv m0 os0 m os ∧ extra m args ∧ ∃ file, args[fi]? = some file ∧
    (file = .null ∨ ∃ gw : GzWitness, file = .ptr gw.gzBid 0 ∧ GzStateInv prog.tags gEnv m gw ∧
      HeapBlocksFreshFromLib m0 os0 gw.ownedList ∧ OsStrerrorValid m0 m os (fun b => b ∈ gw.ownedList) ∧
      GzStrmMsgSafe prog.tags m os gw.gzBid)

/-- Body postcondition: either nothing changed, or one coherent read step on the handle at argument `fi`
that additionally writes the caller buffer of argument `bi` (`gzraBufSet`). -/
def GzraPostW (retOk : List Val → Val → Prop) (fi bi : Nat) (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (m : Mem) (os : OSState) (args : List Val) (ret : Val) (m' : Mem) (os' : OSState) : Prop :=
  retOk args ret ∧ (∀ rb, os.readBudget = some rb → ∃ rb', os'.readBudget = some rb' ∧ rb' ≤ rb) ∧
  (os.readBudget.isSome = true → os'.readBudget.isSome = true) ∧
  ((OSLocalEffect m m' os os' [] (fun _ => False) (fun _ => False) (fun _ => False) ∧
      os'.strerrorBlk = os.strerrorBlk) ∨
    ∃ gb, args[fi]? = some (.ptr gb 0) ∧
      readIntField? prog.tags m (.ptr gb 0) "gz_state" "mode" = some 7247 ∧
      ∀ gw : GzWitness, gw.gzBid = gb → GzStateInv prog.tags gEnv m gw → GzReadStepPre prog gEnv m0 os0 m os gw →
        ∃ gw', FrozenGzReadStepPost prog gEnv m0 os0 m os gw (gzraBufSet m args bi) m' os' gw' ∧
          GzStateInv prog.tags gEnv m' gw')

theorem gzraW_stepPre_of_inv {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {v : ClientView} {owned : BlockSet} {m : Mem} {os : OSState} {gw : GzWitness}
    (hInv : ZlibInv prog gEnv m0 os0 v owned m os) (hhas : gw.gzBid ∈ v.gzFiles)
    (hgw : GzStateInv prog.tags gEnv m gw) (hown : ∀ b ∈ gw.ownedList, owned b)
    (hfresh : HeapBlocksFreshFromLib m0 os0 gw.ownedList)
    (hmode : readIntField? prog.tags m (.ptr gw.gzBid 0) "gz_state" "mode" = some 7247) :
    GzReadStepPre prog gEnv m0 os0 m os gw :=
  ⟨hInv.toLibGlobalsOk, GzStateInvBase.weaken (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) hgw, hmode, hfresh,
    fun b hb => let ⟨h1, h2, h3, h4⟩ := hInv.strerrorValid hb; ⟨fun hm => h1 (hown b hm), h2, h3, h4⟩,
    hInv.gzMsgSafe gw.gzBid hhas⟩

theorem gzraW_post_ext {retOk : List Val → Val → Prop} {fi bi : Nat} {prog : Prog} {gEnv : Env} {m0 : Mem}
    {os0 : OSState} {m m1 m2 : Mem} {os os' : OSState} {args : List Val} {rv : Val}
    (hle : m1.nextBlock ≤ m2.nextBlock) (hblks : ∀ b, m2.blocks b = m1.blocks b)
    (hpo : GzraPostW retOk fi bi prog gEnv m0 os0 m os args rv m1 os') :
    GzraPostW retOk fi bi prog gEnv m0 os0 m os args rv m2 os' := by
  obtain ⟨hr, hb1, hb2, hcase⟩ := hpo
  refine ⟨hr, hb1, hb2, ?_⟩
  rcases hcase with ⟨heff, hstr⟩ | ⟨gb, hhd, hmode, hstep⟩
  · exact Or.inl ⟨heff.post_ext hle hblks, hstr⟩
  · refine Or.inr ⟨gb, hhd, hmode, fun gw hgb hgw hst => ?_⟩
    obtain ⟨gw', F, hT⟩ := hstep gw hgb hgw hst
    exact ⟨gw', F.post_ext hle hblks, GzStateInvBase.congr_blocks (fun b _ => hblks b) (fun b _ _ _ _ => hblks b) hT⟩

/-- `GzraPostW` with the read-side rest clause carried from entry to exit (handle at argument `fi`). -/
abbrev GzraPostWR (retOk : List Val → Val → Prop) (fi bi : Nat) (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (m : Mem) (os : OSState) (args : List Val) (ret : Val) (m' : Mem) (os' : OSState) : Prop :=
  GzraPostW retOk fi bi prog gEnv m0 os0 m os args ret m' os' ∧ GzraRestImp fi prog.tags m args m'

/-- `ContractSafe` of a public read function (handle at argument `fi`, written buffer at argument `bi`)
from its body VC against `GzraPreW` / `GzraPostW`. -/
theorem gzra_safe_of_bodyW {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {userWrite : BlockSet} {userExt : ExtHandler} {c : FnContract ClientView}
    {specs : SafeSpecEnv prog zlibPointerConfig (zlibExt userExt)}
    {fn : FnDef} {annS annT : AnnStmt} {protoRetTy : CTy} {protoParamTys : List CTy}
    {retOk : List Val → Val → Prop} {extra : Mem → List Val → Prop} {fi bi : Nat}
    (hW10 : ∀ v owned m os, ZlibInv prog gEnv m0 os0 v owned m os → StreamsApartStrerror v os)
    (hfn : prog.fns c.fnName = some fn) (hname : fn.name = c.fnName)
    (hnonvar : c.variadic = false ∧ fn.variadic = false)
    (hproto : prog.fnProtos c.fnName = some (protoRetTy, protoParamTys, false))
    (hptys : List.map (fun p => p.ty.unqual) fn.params = List.map CTy.unqual c.paramTys)
    (hsimple : ∀ p ∈ fn.params, IsSimpleParamTy p.ty)
    (heS : annS.erase = fn.body) (heT : annT.erase = fn.body)
    (hretTy : fn.retTy.isVoid = false) (hrv : ∀ args rv, retOk args rv → ValScalarTyped fn.retTy rv)
    (hp0 : ¬ (match c.paramTys[0]?.map CTy.unqual with
         | some (.ptr inner) => match inner.unqual with | .structTy "z_stream_s" => true | _ => false
         | _ => false))
    (hrdy : ∀ owned v m args, c.pre prog.tags owned v m args → ∃ file, args[fi]? = some file ∧ GzReady v file)
    (hextra : ∀ owned v m args, c.pre prog.tags owned v m args → extra m args)
    (hdisj : ∀ owned v m args b, c.pre prog.tags owned v m args → (args[bi]?).bind PtrBlock = some b → ¬ owned b)
    (hmod : ∀ owned v m args b, c.pre prog.tags owned v m args → (args[bi]?).bind PtrBlock = some b →
      c.modSet prog.tags owned v m args b)
    (hcast : ∀ owned v m args m' ret, c.pre prog.tags owned v m args → retOk args ret →
      ∃ cv, (if protoRetTy.isVoid = true then cv = .void else Sem.castVal m' protoRetTy ret = some cv) ∧
        c.post prog.tags owned v m args cv m' v)
    (hvc : vcFnSafeSplit prog zlibPointerConfig specs fn annS annT (GzraPreW extra fi prog gEnv m0 os0)
      (fun m os args ret m' os' => GzraPostW retOk fi bi prog gEnv m0 os0 m os args ret m' os' ∧
        GzraRestImp fi prog.tags m args m')) :
    ContractSafe prog gEnv (zlibExt userExt) (ZlibInv prog gEnv m0 os0) userWrite c := by
  refine vcFnSafeSplit_to_contractSafe (pre := GzraPreW extra fi prog gEnv m0 os0)
    (post := fun m os args ret m' os' => GzraPostW retOk fi bi prog gEnv m0 os0 m os args ret m' os' ∧
      GzraRestImp fi prog.tags m args m')
    hfn hname hnonvar hproto hptys hsimple heS heT
    (Or.inr ⟨hretTy, fun _ _ args rv _ _ hp => hrv args rv hp.1.1⟩)
    (fun _ _ _ _ _ _ _ hle hblks hpo => ⟨gzraW_post_ext hle hblks hpo.1, hpo.2.congr_post hblks⟩)
    (fun _ _ _ _ _ _ _ hb hp => hp.1.2.2.1 hb) hvc ?_ ?_
  · intro v owned m os args hInv hcp _ _ _
    obtain ⟨file, hfile, hrd⟩ := hrdy owned v m args hcp
    refine ⟨hInv.toLibGlobalsOk, hextra owned v m args hcp, file, hfile, ?_⟩
    rcases hrd with rfl | ⟨⟨b0, rfl⟩, gb, hpb, hhas⟩
    · exact Or.inl rfl
    simp only [PtrBlock, Option.some.injEq] at hpb
    subst hpb
    obtain ⟨_, _, gw, _, _, _, _, _, _, _, _, hgb, hgwinv, hgw_own, hfresh⟩ := hInv.lookup_gz hhas
    subst hgb
    exact Or.inr ⟨gw, rfl, hgwinv, hfresh,
      fun b hb => let ⟨h1, h2, h3, h4⟩ := hInv.strerrorValid hb; ⟨fun hm => h1 (hgw_own b hm), h2, h3, h4⟩,
      hInv.gzMsgSafe gw.gzBid hhas⟩
  · intro v owned m os args ret m' os' hInv hcp _ hdo hstrm hpo
    obtain ⟨⟨hr, _, _, hcase⟩, hRI⟩ := hpo
    obtain ⟨cv, hcv, hcpost⟩ := hcast owned v m args m' ret hcp hr
    refine ⟨cv, hcv, ?_⟩
    rcases hcase with ⟨heff, hstr⟩ | ⟨gb, hhd, hmode, hstep⟩
    · have hInv' := hInv.os_ro heff hstr
      refine ⟨owned, v, hcpost, ?_, hInv', ownershipStep_same, OSLocalEffect.to_osStepPreserved heff,
        OSLocalEffect.to_framePreserved heff (fun b _ hna => ⟨touchesBlock_nil b, id, id,
          fun he => hna (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl he))))), fun _ => hstr⟩) (fun _ _ _ h => h),
        OSLocalEffect.to_noHeapLeak heff (fun _ h => h.elim), hInv'.empty_owned⟩
      intro key k hmem _
      have hbeq : m'.blocks key.1 = m.blocks key.1 :=
        OSLocalEffect.blocks_eq_of_isSome heff (hInv.stream_blk_some hmem) (touchesBlock_nil _) id id
          (hInv.stream_ne_errno hmem) (fun _ => hstr)
      simp [Mem.readBytes, hbeq]
    obtain ⟨file, hfile, hrd⟩ := hrdy owned v m args hcp
    rw [hfile, Option.some.injEq] at hhd
    subst hhd
    rcases hrd with hc | ⟨_, gb', hpb, hhas⟩
    · cases hc
    simp only [PtrBlock, Option.some.injEq] at hpb
    subst hpb
    obtain ⟨_, _, gw, _, _, _, _, _, _, _, _, hgb, hgwinv, hgw_own, hfresh⟩ := hInv.lookup_gz hhas
    subst hgb
    obtain ⟨gw', F, hT⟩ := hstep gw rfl hgwinv (gzraW_stepPre_of_inv hInv hhas hgwinv hgw_own hfresh hmode)
    have hrr : GzReadRest prog.tags m' gw'.gzBid := by
      rw [F.1.2.2.1]; exact hRI _ hfile (hInv.gzReadRest _ hhas)
    have hnp0 : ¬ (match c.paramTys[0]?.map CTy.unqual with
        | some (.ptr inner) => inner.unqual = .structTy "z_stream_s" | _ => False) := by
      intro h
      apply hp0
      cases h0 : c.paramTys[0]?.map CTy.unqual with
      | none => simp [h0] at h
      | some t =>
        cases t with
        | ptr inner => simp [h0] at h ⊢; simp [h]
        | _ => simp [h0] at h
    have hU_str : ∀ key k, gzraBufSet m args bi key.1 → (key, k) ∉ v.streams := fun key k hb hk =>
      hnp0 (hstrm key k hk (hmod owned v m args key.1 hcp hb.1)).1
    obtain ⟨owned', hfr, hgw'own, hInv'⟩ := gzra_invStepW_of_apart hInv hhas hgwinv (hW10 _ _ _ _ hInv)
      (fun b hb => hdisj owned v m args b hcp hb.1) (fun b hb => hb.2) hU_str F hT hrr (gzraBufSet_ne_errno hdo)
    obtain ⟨_, mr, mb, heff, hmodF⟩ := F
    have hnt_streams : ∀ key k, (key, k) ∈ v.streams →
        (args[0]? ≠ some (.ptr key.1 key.2) ∨
          (match c.paramTys[0]?.map CTy.unqual with | some (.ptr inner) => inner.unqual ≠ .structTy "z_stream_s" | _ => True)) →
        m'.readBytes key.1 key.2 (sizeofTy prog.tags (.structTy "z_stream_s")) =
        m.readBytes key.1 key.2 (sizeofTy prog.tags (.structTy "z_stream_s")) := by
      intro key k hmem _
      have hsome := hInv.stream_blk_some hmem
      have hnot_own : ¬ owned key.1 := by
        rcases hInv with ⟨_, _, _, _, sW, _, hms, _, _, _, _, hst, _⟩
        rw [← hms] at hmem; obtain ⟨p, hp, hpe⟩ := List.mem_map.mp hmem
        have hkey : p.1 = key := congrArg Prod.fst hpe; subst hkey; exact (hst p hp).2.1
      have hnot_own' : ¬ owned' key.1 := fun ho' =>
        (hfr.1 key.1 ho').elim hnot_own (fun hn => by rw [Option.isNone_iff_eq_none.mp hn] at hsome; cases hsome)
      have hbeq : m'.blocks key.1 = m.blocks key.1 :=
        OSLocalEffect.blocks_eq_of_isSome heff hsome
          (fun ht => by
            rcases hmodF key.1 (Or.inl ht) with h | h | h
            · exact hnot_own (hgw_own _ h)
            · exact hnot_own' (hgw'own _ h)
            · exact hU_str key k h hmem)
          (fun hm => by
            rcases hmodF key.1 (Or.inr hm) with h | h | h
            · exact hnot_own (hgw_own _ h)
            · exact hnot_own' (hgw'own _ h)
            · exact hU_str key k h hmem)
          (fun hf => hnot_own (hgw_own _ hf.1))
          (hInv.stream_ne_errno hmem)
          (fun hs => False.elim (hInv.strerrorApart key k hmem hs))
      simp [Mem.readBytes, hbeq]
    refine ⟨owned', v, hcpost, hnt_streams, hInv', hfr, OSLocalEffect.to_osStepPreserved heff, ?_,
      OSLocalEffect.to_noHeapLeak heff (fun b ha => hgw'own b ha.1), hInv'.empty_owned⟩
    refine OSLocalEffect.to_framePreserved heff (fun b _ hna => ⟨fun ht => hna ?_, fun hm => hna ?_,
      fun hf => hna (Or.inl (hgw_own b hf.1)), fun he => hna (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl he))))),
      fun hs => absurd (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hs)))))) hna⟩)
      (fun b _ hna ha => hna (Or.inr (Or.inl (hgw'own b ha.1))))
    · rcases hmodF b (Or.inl ht) with h | h | h
      · exact Or.inl (hgw_own b h)
      · exact Or.inr (Or.inl (hgw'own b h))
      · exact Or.inr (Or.inr (Or.inl (hmod owned v m args b hcp h.1)))
    · rcases hmodF b (Or.inr hm) with h | h | h
      · exact Or.inl (hgw_own b h)
      · exact Or.inr (Or.inl (hgw'own b h))
      · exact Or.inr (Or.inr (Or.inl (hmod owned v m args b hcp h.1)))

end Zlib.Proof.GzreadApi

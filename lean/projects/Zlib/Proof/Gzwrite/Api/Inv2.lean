import Zlib.Proof.Gzwrite.Api.Inv

/-! # `ZlibInv` across a coherent write step (`Zlib.Proof.GzwriteApiInv2`)

`gzwa_invStep_of_apart`: the content of `GzwaInvStep`, under `GzwaStrerrorApart v os` (finding W10: `ZlibInv` does
not state that a stream cell of the view is not the current `strerror` buffer; a write step that replaces that
buffer frees the old one, which would break a stream whose `z_stream` cell were that block.  True of every
reachable state — the `strerror` buffer is library-internal, and each API call's arguments are disjoint from it —
but not derivable from `ZlibInv`.  Fix: add `∀ (b, k) ∈ v.streams, os.strerrorBlk ≠ some b` to `ZlibInv`.) -/

namespace Zlib.Proof.GzwriteApi
open C99 Machine C99.Sem C99.Proof VCGen Zlib.Spec Zlib.Proof Zlib.Proof.GzlibCore
set_option maxRecDepth 200000

/-- W10: no stream cell of the view is the current `strerror` buffer. -/
def GzwaStrerrorApart (v : ClientView) (os : OSState) : Prop :=
  ∀ key k, (key, k) ∈ v.streams → os.strerrorBlk ≠ some key.1

private theorem gzwa_some_none {α : Type} {o : Option α} (h1 : o.isSome = true) (h2 : o.isNone = true) : False := by
  cases o <;> simp at h1 h2

/-- `strm.msg` of a read handle with buffers points to a block live in `m`. -/
theorem gzwa_msg_live {tags : TypeEnv} {gEnv : Env} {m : Mem} {gw : GzWitness}
    (hg : GzStateInv tags gEnv m gw) {size : Nat}
    (hsz : readNatField? tags m (.ptr gw.gzBid 0) "gz_state" "size" = some size) (hpos : 0 < size)
    (hmode : readIntField? tags m (.ptr gw.gzBid 0) "gz_state" "mode" = some 7247) {mb : BlockId}
    (hmsg : readField? tags m (.ptr gw.gzBid 136) "z_stream_s" "msg" = some (.ptr mb 0)) :
    (m.blocks mb).isSome = true := by
  rcases hg with ⟨_, _, _, _, hrest⟩
  rcases hrest with ⟨mode, fd, size', want, direct, again, past, level,
      strategy, skip, err, xHave, xPos,
      f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13,
      b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, hmr, hmw, hsz0, hread, hwrite⟩
  rw [hsz] at f3; cases f3
  rw [hmode] at f1; cases f1
  obtain ⟨_, inBid, outBid, iw, inBlk, outBlk, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hsm, _, _⟩ :=
    hread ⟨hpos, rfl⟩
  obtain ⟨smsg, hsmsg, hp⟩ := hsm
  rw [hmsg] at hsmsg; cases hsmsg
  rcases hp with h | ⟨mb', mblk, h, hm, _⟩
  · cases h
  · cases h; simp [hm]

/-- A write-mode handle has `x.have = 0`, hence its read rest point. -/
theorem gzwa_readRest_of_inv {tP cX cI : Bool} {tags : TypeEnv} {gEnv : Env} {m : Mem} {gw : GzWitness}
    (h : GzStateInvBase tP cX cI tags gEnv m gw)
    (hmode : readIntField? tags m (.ptr gw.gzBid 0) "gz_state" "mode" = some 31153) :
    GzReadRest tags m gw.gzBid := by
  rcases h with ⟨_, _, _, _, mode, _, size, _, _, _, _, _, _, _, _, xHave, _,
    f1, _, _, _, _, _, _, _, _, _, _, f12, _, _, _, _, _, _, _, _, _, _, _, _, _, hsz0, _, hwrite⟩
  rw [hmode] at f1; cases f1
  refine GzReadRest.of_have0 ?_
  rw [f12]; congr 1
  by_cases hs : size = 0
  · exact (hsz0 hs).2.2.2.1
  · exact (hwrite ⟨Nat.pos_of_ne_zero hs, rfl⟩).2.1

/-- **The write-step invariant lemma** (content of `GzwaInvStep`), under W10's apartness. -/
theorem gzwa_invStep_of_apart {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {v : ClientView} {owned : BlockSet} {m : Mem} {os : OSState} {m' : Mem} {os' : OSState} {gw gw' : GzWitness}
    (hinv : ZlibInv prog gEnv m0 os0 v owned m os) (hhas : gw.gzBid ∈ v.gzFiles)
    (hgw : GzStateInv prog.tags gEnv m gw) (hapart : GzwaStrerrorApart v os)
    (F : FrozenGzWriteStepPost prog gEnv m0 os0 m os gw m' os' gw') (hrest' : GzWriteRest prog.tags m' gw'.gzBid) :
    ∃ owned' : BlockSet, OwnershipStep m m' owned owned' ∧ (∀ b ∈ gw'.ownedList, owned' b) ∧
      ZlibInv prog gEnv m0 os0 v owned' m' os' := by
  have hc := hinv
  have hbase := hc.toBaseInv
  have hall := hc.toAllProps
  obtain ⟨streamWits, gzWits, gw0, hms, hmg, hnd_v, hnd_all, hown, hst, hgz, hgw_mem, hgw_bid, hgw0_inv, _,
    hfresh0⟩ := hinv.lookup_gz hhas
  have hgeq : gw0 = gw := gzWitness_eq_of_inv hgw_bid hgw0_inv hgw
  subst hgeq
  obtain ⟨P, mr, mb, heff, hbnd⟩ := F
  obtain ⟨_, _, _, hbid', _, hinv', hmode', hfresh', hnew, _, _, _, _, _, hmsg'⟩ := P
  obtain ⟨l1, l2, rfl⟩ := List.append_of_mem hgw_mem
  -- basic facts
  have hlive_own : ∀ b, owned b → ∃ blk, m.blocks b = some blk ∧ blk.kind = .heap ∧ blk.perm = .rw :=
    fun b hb => (hc.owned_heap_not_m0 hb).1
  have hnew_none : ∀ b ∈ gw'.ownedList, b ∉ gw0.ownedList → m.blocks b = none := fun b hb hnb => by
    have := hnew b hb hnb
    cases h : m.blocks b with
    | none => rfl
    | some _ => rw [h] at this; cases this
  have hunt_live : ∀ b, (m.blocks b).isSome = true → b ∉ gw0.ownedList →
      ¬ TouchesBlock mr b ∧ ¬ mb b ∧ ¬ (b ∈ gw0.ownedList ∧ b ∉ gw'.ownedList) := by
    intro b hs hng
    have key : b ∈ gw0.ownedList ∨ b ∈ gw'.ownedList → False := fun h =>
      h.elim hng (fun h' => by rw [hnew_none b h' hng] at hs; cases hs)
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
    refine gzwa_nodup_replace hnd_all hinv'.1 (fun x hx hnx => ?_)
    have hno : ¬ owned x := fun ho => by
      obtain ⟨blk, hb, _⟩ := hlive_own x ho; rw [hnew_none x hx hnx] at hb; cases hb
    exact ⟨fun h => hno (hold x (Or.inl h)), fun h => hno (hold x (Or.inr (Or.inl h))),
      fun h => hno (hold x (Or.inr (Or.inr (Or.inr h))))⟩
  have hmg' : (l1 ++ gw' :: l2).map GzWitness.gzBid = v.gzFiles := by
    simp only [List.map_append, List.map_cons, hbid']; simpa [List.map_append, List.map_cons] using hmg
  have hm0 : ∀ b, (m0.blocks b).isSome = true → b ≠ os0.errnoBlk →
      ¬ TouchesBlock mr b ∧ ¬ mb b ∧ ¬ (b ∈ gw0.ownedList ∧ b ∉ gw'.ownedList) ∧
        (os.strerrorBlk = some b → os'.strerrorBlk = os.strerrorBlk) := by
    intro b hm0b _
    have hng : b ∉ gw0.ownedList := fun h => gzwa_some_none hm0b (hfresh0 b h).1
    have hng' : b ∉ gw'.ownedList := fun h => gzwa_some_none hm0b (hfresh' b h).1
    exact ⟨fun ht => (hbnd b (Or.inl ht)).elim hng hng', fun hm => (hbnd b (Or.inr hm)).elim hng hng',
      fun hf => hng hf.1, fun hs => False.elim (gzwa_some_none hm0b (hc.strerrorValid hs).2.1)⟩
  -- untouched blocks owned by the other witnesses
  have hS : ∀ b, owned b → b ∉ gw0.ownedList →
      ¬ TouchesBlock mr b ∧ ¬ mb b ∧ ¬ (b ∈ gw0.ownedList ∧ b ∉ gw'.ownedList) ∧ b ≠ os.errnoBlk ∧
        (os.strerrorBlk = some b → os'.strerrorBlk = os.strerrorBlk) := fun b ho hng => by
    obtain ⟨blk, hb, _⟩ := hlive_own b ho
    obtain ⟨h1, h2, h3⟩ := hunt_live b (by simp [hb]) hng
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
    obtain ⟨h1, h2, h3⟩ := hunt_live p.1.1 hps hng
    have hpv : (p.1, p.2.kind) ∈ v.streams := by
      rw [← hms]; exact List.mem_map.mpr ⟨p, hp, rfl⟩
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
    obtain ⟨h1, h2, h3⟩ := hunt_live b (by simp [hb]) hng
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
      refine ⟨fun p hp => gzwa_stream_untouched_x heff (hst p hp).1 (hpno p hp) (hsb p hp)
          (hS_stream p hp) hroG hxl hxd (hwin' p hp), fun g hg => ?_⟩
      have hgv : g.gzBid ∈ v.gzFiles := by rw [← hmg]; exact List.mem_map_of_mem (hgz_mem g hg)
      refine gzwa_gz_congr_x (fun b hb => ?_) hroG hxl hxd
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
      have := gzwa_msg_live hgI hsz hpos hmode hm
      rw [hbn] at this; cases this
  have hrest_other : ∀ g, (g ∈ l1 ∨ g ∈ l2) → GzRest prog.tags m' g.gzBid := by
    intro g hg
    have hgv : g.gzBid ∈ v.gzFiles := by rw [← hmg]; exact List.mem_map_of_mem (hgz_mem g hg)
    have hgI := hgz g (hgz_mem g hg)
    have hgb : m'.blocks g.gzBid = m.blocks g.gzBid := by
      obtain ⟨blk, hbm, _, _⟩ := hgI.owned_heap g.gzBid (by simp [GzWitness.ownedList])
      obtain ⟨h1, h2, h3, h4, h5⟩ := hS_gz g hg g.gzBid (by simp [GzWitness.ownedList])
      exact OSLocalEffect.blocks_eq_of_isSome heff (by simp [hbm]) h1 h2 h3 h4 h5
    exact (hc.gzRest g.gzBid hgv).congr_block hgb
  refine ⟨owned', ⟨hfreshO, fun b hb => owned_after_gz_step heff ((hown b).mp hb)⟩, hgw'_own, ?_⟩
  refine OSLocalEffect_to_ZlibInv hc heff hm0 streamWits (l1 ++ gw' :: l2) hms hmg' hnd_v hnd_all'
    (fun _ => Iff.rfl) (fun p hp => ⟨hothers.1 p hp, ?_, ?_⟩) (fun g hg => ?_) (fun g hg => ?_)
    (fun g hg => ?_) (noNewStreams (fun _ h => h))
    (Or.inl (by
      have herrS : (m.blocks os.errnoBlk).isSome = true := by
        obtain ⟨eblk, heb, _⟩ := hbase.errnoValid; rw [heb]; rfl
      have hng : os.errnoBlk ∉ gw0.ownedList := fun h =>
        (hc.owned_heap_not_m0 (hold _ (Or.inr (Or.inr (Or.inl h))))).2.2 hbase.errnoBlkEq
      exact ⟨(hunt_live _ herrS hng).1, (hunt_live _ herrS hng).2.1⟩))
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
      · exact ⟨hrest', gzwa_readRest_of_inv hinv' hmode'⟩
      · exact hrest_other g (Or.inr h2)

/-- The two facts of `ZlibInv` the public layer needs and the frozen `ZlibInv` did not state (W10's apartness
and the W3 rest point); both are conjuncts of the refrozen `ZlibInv`. -/
def GzwaZlibInvGap (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) : Prop :=
  (∀ v owned m os, ZlibInv prog gEnv m0 os0 v owned m os → GzwaStrerrorApart v os) ∧
  (∀ v owned m os gb, ZlibInv prog gEnv m0 os0 v owned m os → gb ∈ v.gzFiles → GzwaRest prog.tags m gb)

/-- `GzwaInvStep` from the two `ZlibInv` facts. -/
theorem gzwa_invStep {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (hW10 : GzwaZlibInvGap prog gEnv m0 os0) :
    GzwaInvStep prog gEnv m0 os0 :=
  ⟨hW10.2, fun _ _ _ _ _ _ _ _ hinv hhas hgw F hR => gzwa_invStep_of_apart hinv hhas hgw (hW10.1 _ _ _ _ hinv) F hR⟩

/-- Both facts are conjuncts of the refrozen `ZlibInv`. -/
theorem gzwa_zlibInvGap {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} : GzwaZlibInvGap prog gEnv m0 os0 :=
  ⟨fun _ _ _ _ hInv => hInv.strerrorApart, fun _ _ _ _ gb hInv hhas => hInv.gzWriteRest gb hhas⟩

end Zlib.Proof.GzwriteApi

import Zlib.Proof.Deflate.Reset.SafeCore
import Zlib.Proof.Deflate.Api.Base

/-!
# `deflateReset`: public API safety (`Zlib.Proof.DeflateResetSafeTop`)
-/

namespace Zlib.Proof

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate

set_option maxRecDepth 200000
set_option maxHeartbeats 1600000

private theorem nodup_append_disj_aux_de_ru {α : Type _} {l₁ l₂ : List α}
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


private theorem stream_ne_errno_aux_de_ru {prog : Prog} {gEnv : Env} {m0 m : Mem} {os0 os : OSState}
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


private theorem stream_owned_disj_de_ru {streamWits : List (BlockId × StreamWit)} {sb : BlockId} {iw : DeflateWitness}
    (hnd_sflat : (streamWits.flatMap (fun p => p.2.ownedList)).Nodup)
    (hsw0_mem : (sb, .deflate iw) ∈ streamWits) :
    ∀ p ∈ streamWits, p.1 ≠ sb → ∀ y ∈ p.2.ownedList, y ∉ iw.ownedList := by
  intro p hp hne
  have hp_ne : p ≠ (sb, .deflate iw) := fun heq => hne (congrArg Prod.fst heq)
  induction streamWits with
  | nil => cases hp
  | cons hd tl ih =>
    rw [List.flatMap_cons] at hnd_sflat
    obtain ⟨_, hnd_tl, hd_disj⟩ := nodup_append_disj_aux_de_ru hnd_sflat
    rcases List.mem_cons.mp hp with rfl | hpt <;> rcases List.mem_cons.mp hsw0_mem with h0hd | h0tl
    · exact False.elim (hp_ne h0hd.symm)
    · intro y hy hy_iw; exact hd_disj y hy (List.mem_flatMap.mpr ⟨(sb, .deflate iw), h0tl, hy_iw⟩)
    · subst h0hd; intro y hy hy_iw; exact hd_disj y hy_iw (List.mem_flatMap.mpr ⟨p, hpt, hy⟩)
    · exact ih hnd_tl h0tl hpt

private theorem eq_of_nodup_map_fst_aux_ru {α β : Type _} {l : List (α × β)}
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


/-- `ZlibInv` update for a live `deflate` stream `(sb, .deflate dw)` whose `z_stream` cell and owned blocks
were mutated in place (same witness `dw`). Covers `deflateReset`. -/
theorem ZlibInv.update_deflate_stream
    {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {v : ClientView} {owned : BlockSet} {m m' : Mem} {os : OSState}
    {sb : BlockId} {iw : DeflateWitness}
    (hInv : ZlibInv prog gEnv m0 os0 v owned m os)
    (hhas : (sb, .deflate) ∈ v.streams)
    (hsb_tc : TypedCell prog.tags m (.ptr sb 0) (.structTy "z_stream_s"))
    (hsb_not_own : ¬ owned sb)
    (hiw_inv : DeflateStateInv prog.tags gEnv m (.ptr sb 0) iw)
    (hiw_inv' : DeflateStateInv prog.tags gEnv m' (.ptr sb 0) iw)
    (hdt : ∃ dt, readIntField? prog.tags m' (.ptr sb 0) "z_stream_s" "data_type" = some dt)
    (hslk' : DeflateRestSlack prog.tags m' iw)
    (heff : LocalEffect m m' os os [(sb, 0, 112)] (fun b => b ∈ iw.ownedList) (fun _ => False) (fun _ => False)) :
    ZlibInv prog gEnv m0 os0 v owned m' os := by
  obtain ⟨streamWits, gzWits, sw0, hms, hmg, hnd_v, hnd_all, hown, hst, hgz,
    hsw0_mem, hsw0_kind, hsw0_inv, _, hsw0_own, hsw0_fresh⟩ := hInv.lookup_stream hhas
  have hnd_sw_fst : (streamWits.map Prod.fst).Nodup := by
    have heq : streamWits.map Prod.fst = v.streams.map Prod.fst := by rw [← hms, List.map_map]; rfl
    rw [heq]; exact hnd_v
  obtain ⟨hnd_sflat, _, hdisj_sg⟩ := nodup_append_disj_aux_de_ru hnd_all
  have hsw0_eq : sw0 = .deflate iw := by
    cases sw0 with
    | inflate _ | inflateBack _ => cases hsw0_kind
    | deflate iw0 =>
      dsimp only [StreamStateInv] at hsw0_inv
      have := deflateStateInv_unique_de hsw0_inv.1 hiw_inv
      subst this; rfl
  subst hsw0_eq
  rcases hsb_tc with ⟨_, _, sblk0, hpeq0, hsblk0, hsperm0, _, _⟩
  cases hpeq0
  have hm0_ok : ∀ b, (m0.blocks b).isSome = true → b ≠ os0.errnoBlk →
      ¬ TouchesBlock [(sb, 0, 112)] b ∧ b ∉ iw.ownedList ∧ ¬ False := by
    intro b hm0b hne
    have hne_sb : b ≠ sb := hInv.m0_blocks_disjoint_of_writable hsblk0 hsperm0 b hm0b hne
    refine ⟨by rintro ⟨r, hr, hrb⟩; simp at hr; subst hr; exact hne_sb hrb.symm, fun hmem => ?_, id⟩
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
      (by rintro ⟨r, hr, hrb⟩; simp at hr; subst hr; exact hne_sb hrb.symm) hnot_iw id
  have hdisj_other := stream_owned_disj_de_ru hnd_sflat hsw0_mem
  have hsw_old : ∀ p ∈ streamWits, StreamStateInv prog.tags gEnv m p.1 p.2.kind p.2 ∧ p.1 ∉ p.2.ownedList :=
    fun p hp => ⟨(hst p hp).1, fun hm => (hst p hp).2.1 ((hown p.1).mpr (mem_allOwnedList_of_stream hp hm))⟩
  have ⟨⟨hunt_sw, hunt_gz⟩, hunt_gzb⟩ := LocalEffect_to_ZlibInv_untouched_others'
    (owned' := owned) (LocalEffect.to_osLocalEffect heff) hsw_old hgz hroG
    (fun p => p.1 ≠ sb) (fun _ => True)
    (fun p hp hne_p => by
      obtain ⟨hp_inv, hp_not_own, hp_not_win⟩ := hst p hp
      have hp_ne_err : p.1 ≠ os.errnoBlk := stream_ne_errno_aux_de_ru hInv hp_inv
      refine ⟨⟨by rintro ⟨r, hr, hrb⟩; simp at hr; subst hr; exact hne_p hrb.symm,
          fun hm => hp_not_own (hsw0_own _ hm), id, hp_ne_err, fun _ => rfl⟩,
        fun y hy => ⟨by
            rintro ⟨r, hr, hrb⟩; simp at hr; subst hr; dsimp only at hrb; subst hrb
            exact hsb_not_own ((hown sb).mpr (mem_allOwnedList_of_stream hp hy)),
          hdisj_other p hp hne_p y hy, id,
          fun heq => (hInv.owned_heap_not_m0 ((hown y).mpr (mem_allOwnedList_of_stream hp hy))).2.2
            (heq.trans hInv.toBaseInv.errnoBlkEq),
          fun _ => rfl⟩,
        fun ibw heq => ⟨id, fun _ => rfl, fun ho' => hp_not_win ibw heq ho'⟩,
        fun ho' => hp_not_own ho'⟩)
    (fun gw hgw _ y hy => ⟨by
        rintro ⟨r, hr, hrb⟩; simp at hr; subst hr; dsimp only at hrb; subst hrb
        exact hsb_not_own ((hown sb).mpr (mem_allOwnedList_of_gz hgw hy)),
      fun hy_iw => hdisj_sg y (List.mem_flatMap.mpr ⟨(sb, .deflate iw), hsw0_mem, hy_iw⟩)
        (List.mem_flatMap.mpr ⟨gw, hgw, hy⟩),
      id,
      fun heq => (hInv.owned_heap_not_m0 ((hown y).mpr (mem_allOwnedList_of_gz hgw hy))).2.2
        (heq.trans hInv.toBaseInv.errnoBlkEq),
      fun _ => rfl⟩)
  have hsw_inv' : ∀ p' ∈ streamWits,
      StreamStateInv prog.tags gEnv m' p'.1 p'.2.kind p'.2 ∧ ¬ owned p'.1 ∧
      (∀ ibw, p'.2 = .inflateBack ibw → ¬ owned ibw.winBid) := by
    intro p' hp'
    by_cases hp1 : p'.1 = sb
    · have hpe := eq_of_nodup_map_fst_aux_ru hnd_sw_fst hp' hsw0_mem hp1
      subst hpe
      exact ⟨⟨hiw_inv', hdt, hslk'⟩, hsb_not_own, fun _ h => by cases h⟩
    · exact hunt_sw p' hp' hp1
  exact LocalEffect_to_ZlibInv hInv heff hm0_ok streamWits gzWits hms hmg hnd_v hnd_all
    hown hsw_inv' (fun gw hgw => hunt_gz gw hgw trivial)
      (fun gw hgw => hInv.gzSafe_of_blocks hmg hgw (hunt_gzb gw hgw trivial _ (by simp [GzWitness.ownedList])) (congrArg OSState.strerrorBlk heff.2.1))
      (fun gw hgw => hInv.gzRest_of_blocks hmg hgw (hunt_gzb gw hgw trivial _ (by simp [GzWitness.ownedList]))) (noNewStreams (fun _ h => h))
      (Or.inl (errno_fp_single (hInv.stream_ne_errno hhas) (fun h => hInv.owned_ne_errno (hsw0_own _ (by simpa [StreamWit.ownedList] using h)) rfl)))

/-- End-to-end public API safety (`ContractSafe`) for `Zlib.Deflate.deflateReset_contract`. -/
theorem deflateReset_safe {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {userWrite : BlockSet} {userExt : ExtHandler}
    (h : InitLibzAllProps prog gEnv m0 os0) :
    Zlib.Spec.ContractSafe prog gEnv (Zlib.Spec.zlibExt userExt)
      (ZlibInv prog gEnv m0 os0) userWrite Zlib.Deflate.deflateReset_contract := by
  refine (deflateResetCoreSpec h userExt).to_contractSafe_inv
    rfl ⟨rfl, rfl⟩ h.prog_fnProtos_deflateReset rfl
    (fun p hp => by simp [deflateTU_fn_deflateReset] at hp; subst hp; simp [IsSimpleParamTy, CTy.unqual])
    (fun _ _ _ _ hInv hv => hInv.empty_owned hv)
    (fun v owned m os args hInv hcp hawt => ?_)
    (fun v owned m os args ret m' os' hInv hcp hawt hpo => ?_)
  · obtain ⟨strm, rfl, _⟩ := argsWellTyped_1 hawt
    rcases hcp with rfl | ⟨⟨sb, rfl⟩, ⟨sb', hpb, hhas⟩, htc, hdisj⟩
    · exact Or.inl ⟨hInv.toLibGlobalsOk, rfl⟩
    simp only [PtrBlock, Option.some.injEq] at hpb; subst hpb
    obtain ⟨dw, hdw, hnot, hown, hfr⟩ := Zlib.Proof.DeflateApi.ZlibInv.lookup_deflate hInv hhas
    exact Or.inr ⟨hInv.toLibGlobalsOk, .ptr sb 0, sb, 0, dw, rfl, rfl, htc, hdw.1.toAllocInv,
      fun hm => hnot (hown sb hm), hfr⟩
  · obtain ⟨strm, rfl, _⟩ := argsWellTyped_1 hawt
    rcases hpo with ⟨ha, hos_eq, _, ⟨r, rfl, hr⟩, hmu⟩ | ⟨⟨hret, hos_eq, _, strm1, sb1, soff1, dw1, harg1, hsp1,
      halloc1, hinv1, hacc, hti, hto, hgz, _, h4f, _, _, _, _, _, hslkR⟩, sbF, soffF, dwF, hargF, hallocF, heff⟩
    · subst os'
      have hrm2_bv : r = BitVec.ofInt 32 (-2) :=
        BitVec.eq_of_toInt_eq (by dsimp only [IntKind.bits] at *; rw [hr]; decide)
      subst hrm2_bv
      refine ⟨.int .i32 _, C99.Proof.castVal_int_self m' .i32 _,
        [], (fun _ => False), (fun _ => False), (fun _ => False), owned, v,
        LocalEffect.to_osLocalEffect (LocalEffect.of_roExt (MemUnchanged.roExt hmu)),
        (fun b _ htm => by
          rcases htm with h' | h' | h'
          · exact False.elim (touchesBlock_nil b h')
          · exact False.elim h'
          · exact False.elim h'),
        (fun _ h' => False.elim h'), (fun _ ho => Or.inl ho), ?_,
        hInv.roExt (MemUnchanged.roExt hmu)⟩
      simp [Zlib.Deflate.deflateReset_contract]
      done
    subst os' hret hsp1
    injection harg1 with ha1; subst ha1
    injection hargF with haF; injection haF with e1 e2; subst e1 e2
    rcases hcp with hbad | ⟨⟨sb', hzp⟩, ⟨sb'', hpb, hhas⟩, htc0, hdisj0⟩
    · cases hbad
    injection hzp with h1 h2; subst h1 h2
    simp only [PtrBlock, Option.some.injEq] at hpb; subst hpb
    have hsb_not_own : ¬ owned sb1 := hdisj0 sb1 rfl
    obtain ⟨dw0, hdw0, _, hown0, _⟩ := Zlib.Proof.DeflateApi.ZlibInv.lookup_deflate hInv hhas
    have hst_eq : dw1.stBid = dw0.stBid :=
      (Val.ptr.inj (Option.some.inj (halloc1.2.1.1.symm.trans hdw0.1.toAllocInv.2.1.1))).1
    have := DeflateWitness.unique_of_alloc hst_eq halloc1 hdw0.1.toAllocInv; subst this
    have hstF : dwF.stBid = dw1.stBid :=
      (Val.ptr.inj (Option.some.inj (hallocF.2.1.1.symm.trans halloc1.2.1.1))).1
    have := DeflateWitness.unique_of_alloc hstF hallocF halloc1; subst this
    have heff0 : LocalEffect m m' os os [(sb1, 0, 112)] (fun b => b ∈ dwF.ownedList) (fun _ => False)
        (fun _ => False) := by simpa using heff
    have hInv' := ZlibInv.update_deflate_stream hInv hhas htc0 hsb_not_own hdw0 hinv1 hacc.2.2.2 hslkR heff0
    have htc' : TypedCell prog.tags m' (.ptr sb1 0) (.structTy "z_stream_s") := by
      rcases htc0 with ⟨_, _, sblk0, hp, hsb0, hp0, hin0, hal0⟩; cases hp
      obtain ⟨sblk', hsb', hmeta, _⟩ := heff0.2.2.2.1 sb1 sblk0 hsb0 (Or.inl ⟨_, .head _, rfl⟩) id
      exact ⟨sb1, 0, sblk', rfl, hsb', hmeta.2.2.1.trans hp0,
        by simpa [Mem.inBounds, hmeta.1] using hin0, by simpa [Mem.isAligned, hmeta.2.2.2.2] using hal0⟩
    have hst_m : readField? prog.tags m (.ptr sb1 0) "z_stream_s" "state" = some (.ptr dwF.stBid 0) :=
      halloc1.2.1.1
    have hst_m' : readField? prog.tags m' (.ptr sb1 0) "z_stream_s" "state" = some (.ptr dwF.stBid 0) :=
      hinv1.1.2.2.1
    have hsb_st : sb1 ≠ dwF.stBid := fun e => hsb_not_own (e ▸ hown0 _ (by simp [DeflateWitness.ownedList]))
    refine ⟨.int .i32 0, C99.Proof.castVal_int_self m' .i32 0,
      [(sb1, 0, 112)], (fun b => b ∈ dwF.ownedList), (fun _ => False), (fun _ => False), owned, v,
      LocalEffect.to_osLocalEffect heff0, ?_, (fun _ h' => False.elim h'), (fun _ hb => Or.inl hb), ?_, hInv'⟩
    · intro b _ htm
      rcases htm with ⟨rg, hrg, hrb⟩ | hm | hf
      · simp at hrg; subst hrg; subst hrb; exact Or.inr (Or.inr (Or.inl ⟨.ptr _ 0, .head _, rfl⟩))
      · exact Or.inl (hown0 b hm)
      · exact False.elim hf
    · simp [Zlib.Deflate.deflateReset_contract]
      refine Or.inr ⟨htc', hti, hto, ?_, dwF.stBid, by simp [PtrBlock, hsb_st], hst_m', hgz⟩
      intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | hf
      · exact hst_m'.trans hst_m.symm
      · exact h4f f (by simpa using hf)

end Zlib.Proof

import Zlib.Proof.Gzwrite.Api.Close.W9
import Zlib.Proof.Gzread.Pub.Close.R14

/-! # `gzclose_w` semantics: from `gz_error(state, Z_OK, NULL)` to the return (`Zlib.Proof.GzwriteApiCloseW10`)

`gzwa_cw_J`: the read side's `gzrp_closeR_J` (`GzreadPubCloseR13`) for the write handle `gw` after the
`gz_comp` step, ending in the frozen post of the entry handle `gwE` via the accumulated effect
(`GzwaCwAcc`, `gzwa_closeW_finalR`); blocks of `gwE` dropped by the step must already be gone (`hdrop3`). -/

namespace Zlib.Proof.GzwriteApi
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzwrite Zlib.Proof Zlib.Proof.GzlibCore
  Zlib.Proof.GzreadPub
set_option maxRecDepth 200000

theorem gzwa_cw_J {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0)
    {cf cc : CallContract} (hpref : cf.pre = C99.Proof.VCGen.FreePre) (hprec : cc.pre = ClosePre)
    {mE : Mem} {osE : OSState} {gwE : GzWitness} {r : BitVec 32}
    (hgwE : GzStateInv prog.tags gEnv mE gwE)
    (hmodeE : readIntField? prog.tags mE (.ptr gwE.gzBid 0) "gz_state" "mode" = some 31153)
    {m : Mem} {os : OSState} {gw : GzWitness} {ev fdv : BitVec 32} {m3 : Mem} {os3 : OSState}
    (hbid : gw.gzBid = gwE.gzBid)
    (A0 : GzwaCwAcc gwE gw mE m osE os)
    (hsub5 : ∀ b ∈ gw.ownedList, b ∈ gwE.ownedList ∨ (mE.blocks b).isNone = true)
    (hlib : LibGlobalsOk prog gEnv m0 os0 m os) (hnd : gw.ownedList.Nodup)
    (hfresh : HeapBlocksFreshFromLib m0 os0 gw.ownedList)
    (hpathF : readField? prog.tags m (.ptr gw.gzBid 0) "gz_state" "path" = some (.ptr gw.pathBid 0))
    (hpathB : ∃ pblk, m.blocks gw.pathBid = some pblk ∧ pblk.kind = .heap ∧ pblk.perm = .rw ∧
      ∃ plen, m.strlenAt gw.pathBid 0 = some plen)
    (herrF : readField? prog.tags m (.ptr gw.gzBid 0) "gz_state" "err" = some (.int .i32 ev))
    (hmsgN : gw.msg? = none → readField? prog.tags m (.ptr gw.gzBid 0) "gz_state" "msg" = some .null)
    (hmsgS : ∀ mb, gw.msg? = some mb → readField? prog.tags m (.ptr gw.gzBid 0) "gz_state" "msg" = some (.ptr mb 0) ∧
      ∃ mblk, m.blocks mb = some mblk ∧ mblk.kind = .heap ∧ mblk.perm = .rw ∧ ∃ mlen, m.strlenAt mb 0 = some mlen)
    (hb2 : gw.msg?.isSome = true → ev.toInt ≠ -4)
    (hfdF : readField? prog.tags m (.ptr gw.gzBid 0) "gz_state" "fd" = some (.int .i32 fdv))
    (E3 : GzrpEff gw m m3 os os3) (F3 : GzrpGzFrame prog.tags 136 gw.gzBid m m3)
    (hkeep3 : ∀ b, (b = gw.pathBid ∨ gw.msg? = some b) → m3.blocks b = m.blocks b)
    (hgone3 : ∀ b ∈ gw.in?.toList ++ gw.out?.toList ++ GzWitness.streamOwnedList gw.stream?, GzrpGone m3 b)
    (hdrop3 : ∀ b ∈ gwE.ownedList, b ∉ gw.ownedList → GzrpGone m3 b) :
    GzwaCwSemJ prog gEnv m0 os0 cf cc mE osE gw.gzBid r m3 os3 := by
  have hgzO : gw.gzBid ∈ gw.ownedList := by simp [GzWitness.ownedList]
  have hpaO : gw.pathBid ∈ gw.ownedList := by simp [GzWitness.ownedList]
  have hmsgO : ∀ mb, gw.msg? = some mb → mb ∈ gw.ownedList := fun mb hm => by simp [GzWitness.ownedList, hm]
  have hpath_ne_gz : gw.pathBid ≠ gw.gzBid := fun heq => by
    dsimp only [GzWitness.ownedList] at hnd; exact (List.nodup_cons.mp hnd).1 (by simp [heq])
  have hmb_ne : ∀ mb, gw.msg? = some mb → mb ≠ gw.gzBid ∧ mb ≠ gw.pathBid := fun mb hmb => by
    dsimp only [GzWitness.ownedList] at hnd; rw [hmb] at hnd; simp only [Option.toList_some, List.cons_append] at hnd
    have ⟨h1, h2⟩ := List.nodup_cons.mp hnd; have ⟨h3, _⟩ := List.nodup_cons.mp h2
    exact ⟨fun he => h1 (by simp [he]), fun he => h3 (by simp [he])⟩
  have herr0 : os.errnoBlk = os0.errnoBlk := hlib.2.2.errnoBlkEq
  have hgz_ne_err : gw.gzBid ≠ os.errnoBlk := by rw [herr0]; exact (hfresh _ hgzO).2
  have hpa_ne_err : gw.pathBid ≠ os.errnoBlk := by rw [herr0]; exact (hfresh _ hpaO).2
  have hrest_sub : ∀ b ∈ gw.in?.toList ++ gw.out?.toList ++ GzWitness.streamOwnedList gw.stream?, b ∈ gw.ownedList :=
    fun b hb => by
      simp only [GzWitness.ownedList, List.mem_cons, List.mem_append] at hb ⊢
      rcases hb with (h1 | h1) | h1 <;> simp [h1]
  obtain ⟨pblk, hpb, hpk, hpp, plen, hpl⟩ := hpathB
  have hos3e : os3.errnoBlk = os.errnoBlk := gzrp_eff_errno E3
  have hos3s : os3.strerrorBlk = os.strerrorBlk := gzrp_eff_strerror E3
  have lib3 := gzrp_eff_lib hlib hfresh E3
  have hrd3 : ∀ fld fd, gzStateSchema.field? fld = some fd → fd.off + fd.sz ≤ 136 →
      readField? prog.tags m3 (.ptr gw.gzBid 0) "gz_state" fld = readField? prog.tags m (.ptr gw.gzBid 0) "gz_state" fld :=
    F3.2
  refine ⟨?_, fun rv4 m4 os4 hpo4 => ?_⟩
  · -- `GzErrorCorePre`
    have hpath3 := (hrd3 "path" _ (by gz_schema_field_tac) (by decide)).trans hpathF
    have herrI3 : readIntField? prog.tags m3 (.ptr gw.gzBid 0) "gz_state" "err" = some ev.toInt := by
      unfold readIntField?; rw [hrd3 "err" _ (by gz_schema_field_tac) (by decide), herrF]; rfl
    have hmsg3 := hrd3 "msg" _ (by gz_schema_field_tac) (by decide)
    refine ⟨lib3, .ptr gw.gzBid 0, 0, .null, gw.gzBid, gw.pathBid, gw.msg?, rfl, rfl, F3.1,
      fun b hb => hfresh b (by
        simp only [List.mem_cons, List.mem_append, GzWitness.ownedList] at hb ⊢
        rcases hb with rfl | rfl | hm
        · exact Or.inl (Or.inl (Or.inl (Or.inl rfl)))
        · exact Or.inl (Or.inl (Or.inl (Or.inr (Or.inl rfl))))
        · exact Or.inl (Or.inl (Or.inl (Or.inr (Or.inr hm))))),
      hpath3, ⟨pblk, by rw [hkeep3 _ (Or.inl rfl)]; exact hpb, hpk, hpp, plen,
        by rw [strlenAt_congr_block (hkeep3 _ (Or.inl rfl))]; exact hpl⟩,
      ⟨ev.toInt, herrI3, ?_⟩, hpath_ne_gz, hmb_ne, Or.inl rfl, fun _ hc => by cases hc⟩
    cases hmg : gw.msg? with
    | none => exact Or.inl (hmsg3.trans (hmsgN hmg))
    | some mb =>
      obtain ⟨hmf, mblk, hmb, hmk, hmp, mlen, hml⟩ := hmsgS mb hmg
      exact ⟨hb2 (by simp [hmg]), hmsg3.trans hmf, mblk, by rw [hkeep3 _ (Or.inr hmg)]; exact hmb, hmk, hmp, mlen,
        by rw [strlenAt_congr_block (hkeep3 _ (Or.inr hmg))]; exact hml⟩
  · -- after `gz_error`
    obtain ⟨rfl, hos4, _, _, _, gbe, _, mbe?, mbe'?, hargs_e, hst_e, _, heff_e, hnull_e, hmn_e, hfr_e, _⟩ := hpo4
    subst os4; injection hargs_e with h1 hr1; subst h1; injection hst_e with hgb; subst hgb
    injection hr1 with h2 hr2; cases h2; injection hr2 with h3 _; subst h3
    obtain ⟨hmbe'_none, _⟩ := hnull_e rfl; subst hmbe'_none
    have hmsg3 := (hrd3 "msg" _ (by gz_schema_field_tac) (by decide))
    have herrI3 : readIntField? prog.tags m3 (.ptr gw.gzBid 0) "gz_state" "err" = some ev.toInt := by
      unfold readIntField?; rw [hrd3 "err" _ (by gz_schema_field_tac) (by decide), herrF]; rfl
    have hmbe_eq : mbe? = gw.msg? := by
      cases hme : mbe? with
      | none =>
        cases hmg : gw.msg? with
        | none => rfl
        | some mb0 =>
          exfalso
          rcases hmn_e hme with hn | hm4
          · rw [hmsg3, (hmsgS mb0 hmg).1] at hn; cases hn
          · exact hb2 (by simp [hmg]) (Option.some.inj (herrI3.symm.trans hm4))
      | some mb =>
        obtain ⟨hmf2, _⟩ := hfr_e mb hme
        cases hmg : gw.msg? with
        | none => exfalso; rw [hmsg3, hmsgN hmg] at hmf2; cases hmf2
        | some mb0 => rw [hmsg3, (hmsgS mb0 hmg).1] at hmf2; cases hmf2; rfl
    subst hmbe_eq
    have heff4 : OSLocalEffect m3 m4 os3 os3 [(gw.gzBid, 120, 136)] (fun _ => False) (fun _ => False)
        (fun b => gw.msg? = some b) :=
      heff_e.mono (fun _ _ hc => hc) (fun _ hc => hc) (fun _ hc => hc) (fun _ hc => by cases hc)
    have hgz_ne_err3 : gw.gzBid ≠ os3.errnoBlk := by rw [hos3e]; exact hgz_ne_err
    have hpa_ne_err3 : gw.pathBid ≠ os3.errnoBlk := by rw [hos3e]; exact hpa_ne_err
    have E4 := E3.step heff4 (fun b hb => by
        rcases hb with ⟨r, hr, hrb⟩ | hb
        · simp only [List.mem_singleton] at hr; subst hr; rw [← hrb]; exact hgzO
        · exact hb.elim) (fun b hb => hmsgO b hb) (fun _ h => h) rfl rfl
    have F4 := (F3.weaken (L' := 120) (by decide)).step h heff4 hgz_ne_err3
      (fun hm => (hmb_ne _ hm).1 rfl) (fun _ => rfl)
      (fun r hr _ => by simp only [List.mem_singleton] at hr; subst hr; exact Nat.le_refl _)
    have hpb3 : m3.blocks gw.pathBid = some pblk := by rw [hkeep3 _ (Or.inl rfl)]; exact hpb
    have hpb4 : m4.blocks gw.pathBid = some pblk := by
      rw [← hpb3]
      refine heff4.2.2.2.2.1 _ (by simp [hpb3]) (fun ⟨r, hr, hrb⟩ => by
        simp only [List.mem_singleton] at hr; subst hr; exact hpath_ne_gz hrb.symm) id
        (fun hm => (hmb_ne _ hm).2 rfl) hpa_ne_err3 (fun _ => rfl)
    have hgone4 : ∀ b ∈ gw.in?.toList ++ gw.out?.toList ++ GzWitness.streamOwnedList gw.stream?, GzrpGone m4 b :=
      fun b hb => (hgone3 b hb).step heff4
    have hmsgG4 : ∀ mb, gw.msg? = some mb → GzrpGone m4 mb := fun mb hm => by
      obtain ⟨blk, hb, _, hn⟩ := heff4.2.2.2.2.2.2.2.1 mb hm
      exact ⟨hn, Nat.lt_of_lt_of_le (lt_nextBlock_of_some hb) heff4.1⟩
    refine ⟨_, .ptr gw.pathBid 0, gzrp_structAt_of_frame h F4 hpathF (by gz_schema_field_tac : gzStateSchema.field? "path" = some _)
      (by decide) (by decide) hpathF, by simp [FieldVals.set], Or.inr ⟨gw.pathBid, rfl⟩,
      by rw [hpref]; exact Or.inr ⟨gw.pathBid, rfl, pblk, hpb4, hpk⟩, fun rv5 m5 os5 hpo5 => ?_⟩
    -- after `free(state->path)`
    obtain ⟨_, hos5, hnb5, _, hfp5⟩ := hpo5
    subst os5
    obtain ⟨hpn5, hpo5'⟩ := hfp5 gw.pathBid rfl
    have heff5 := OSLocalEffect.of_free_heap (os := os3) hnb5 hpb4 hpk hpn5 hpo5'
    have E5 := E4.step heff5 (fun b hb => hb.elim (fun ht => absurd ht (touchesBlock_nil b)) False.elim)
      (fun b (hb : b = gw.pathBid) => hb ▸ hpaO) (fun _ h => h) rfl rfl
    have F5 := F4.step h heff5 hgz_ne_err3 hpath_ne_gz.symm (fun _ => rfl) (fun r hr => by cases hr)
    have hgone5 := fun b hb => (hgone4 b hb).step heff5
    have hmsgG5 := fun mb hm => (hmsgG4 mb hm).step heff5
    have hpaG5 : GzrpGone m5 gw.pathBid := ⟨hpn5, Nat.lt_of_lt_of_le (lt_nextBlock_of_some hpb4) hnb5⟩
    have lib5 := gzrp_eff_lib hlib hfresh E5
    refine ⟨_, fdv, gzrp_structAt_of_frame h F5 hpathF (by gz_schema_field_tac : gzStateSchema.field? "fd" = some _)
      (by decide) (by decide) hfdF, by simp [FieldVals.set],
      by rw [hprec]; exact ⟨lib5.validErrno, fdv, rfl⟩, fun rv6 m6 os6 hpo6 rr hrr => ?_⟩
    -- after `close(state->fd)`
    have heff6 := OSLocalEffect.of_errnoOnly_valid lib5.validErrno hpo6.1
    have hos6 : os6 = os3 := hpo6.1.1
    subst os6
    have E6 := E5.step heff6 (fun b hb => hb.elim (fun ht => absurd ht (touchesBlock_nil b)) False.elim)
      (fun _ h => h.elim) (fun _ h => h) rfl rfl
    have F6 := F5.step h heff6 hgz_ne_err3 id (fun _ => rfl) (fun r hr => by cases hr)
    obtain ⟨gblk, hgb6, hgk6, _⟩ := F6.1
    refine ⟨by rw [hpref]; exact Or.inr ⟨gw.gzBid, rfl, gblk, hgb6, hgk6⟩, fun rv7 m7 os7 hpo7 => ?_⟩
    -- after `free(state)`
    obtain ⟨_, hos7, hnb7, _, hfp7⟩ := hpo7
    subst os7
    obtain ⟨hgn7, hgo7⟩ := hfp7 gw.gzBid rfl
    have heff7 := OSLocalEffect.of_free_heap (os := os3) hnb7 hgb6 hgk6 hgn7 hgo7
    have E7 := E6.step heff7 (fun b hb => hb.elim (fun ht => absurd ht (touchesBlock_nil b)) False.elim)
      (fun b (hb : b = gw.gzBid) => hb ▸ hgzO) (fun _ h => h) rfl rfl
    have hg5 : ∀ b ∈ gw.ownedList, m7.blocks b = none := by
      intro b hb
      simp only [GzWitness.ownedList, List.mem_cons, List.mem_append] at hb
      rcases hb with ((((rfl | rfl | hm) | hm) | hm) | hm)
      · exact hgn7
      · exact (((hpaG5.step heff6).step heff7)).1
      · exact (((hmsgG5 b (by simpa using hm)).step heff6).step heff7).1
      · exact (((hgone5 b (by simp [hm])).step heff6).step heff7).1
      · exact (((hgone5 b (by simp [hm])).step heff6).step heff7).1
      · exact (((hgone5 b (by simp [hm])).step heff6).step heff7).1
    obtain ⟨mr7, mb7, al7, fr7, heffE, hmE, hfE, haE, hbE, hsE⟩ := E7
    have A7 := A0.step heffE hsub5 hmE hfE haE hbE hsE
    show FrozenGzCloseWPost prog gEnv m0 os0 mE osE [.ptr gw.gzBid 0] _ m7 os3
    rw [hbid]
    refine gzwa_closeW_finalR hgwE hmodeE (A7.final hg5) (fun b hb => ?_)
    by_cases h5 : b ∈ gw.ownedList
    · exact hg5 b h5
    · exact ((((((hdrop3 b hb h5).step heff4).step heff5).step heff6).step heff7)).1

end Zlib.Proof.GzwriteApi

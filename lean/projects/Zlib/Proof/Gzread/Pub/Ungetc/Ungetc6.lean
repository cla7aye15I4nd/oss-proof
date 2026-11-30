import Zlib.Proof.Gzread.Pub.ErrOk
import Zlib.Proof.Gzread.StepTrans

/-! # `gzungetc` tail, segment 3: `if (state->again) gz_error(state, Z_OK, NULL);` (`Zlib.Proof.GzreadPubUngetc6`) -/

namespace Zlib.Proof.GzreadPub
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof Zlib.Proof.GzlibCore
  Zlib.Proof.GzreadApi Zlib.Proof.GzreadRd
set_option maxRecDepth 200000

/-- `GzErrorCorePre` for `gz_error(state, Z_OK, NULL)` on a read handle. -/
theorem gzrp_errOk_pre {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m : Mem} {os : OSState} {gw : GzWitness}
    (hst : GzReadStepPre prog gEnv m0 os0 m os gw) (hgw : GzStateInv prog.tags gEnv m gw) :
    GzErrorCorePre prog gEnv m0 os0 m os [.ptr gw.gzBid 0, .int .i32 0, .null] := by
  obtain ⟨hlib, _, _, hfresh, _, _⟩ := hst
  have hgw' := hgw
  rcases hgw' with ⟨hnd, hgz_blk, ⟨plen, ⟨pblk, hpb_m, hpk_m, hpp_m, _, _⟩, hplen_m, hpath_f⟩, hmsg_m,
    _, _, _, _, _, _, _, _, _, _, err, _, _, _, _, _, _, _, _, _, _, _, _, f11, _, _, _, b2, _⟩
  have hpath_ne_gz : gw.pathBid ≠ gw.gzBid := fun heq => by
    dsimp only [GzWitness.ownedList] at hnd; exact (List.nodup_cons.mp hnd).1 (by simp [heq])
  have hmb_ne : ∀ mb, gw.msg? = some mb → mb ≠ gw.gzBid ∧ mb ≠ gw.pathBid := fun mb hmb => by
    dsimp only [GzWitness.ownedList] at hnd; rw [hmb] at hnd; simp only [Option.toList_some, List.cons_append] at hnd
    have ⟨h1, h2⟩ := List.nodup_cons.mp hnd; have ⟨h3, _⟩ := List.nodup_cons.mp h2
    exact ⟨fun he => h1 (by simp [he]), fun he => h3 (by simp [he])⟩
  refine ⟨hlib, .ptr gw.gzBid 0, 0, .null, gw.gzBid, gw.pathBid, gw.msg?, rfl, rfl, hgz_blk,
    fun b hb => hfresh b (by
      simp only [List.mem_cons, List.mem_append, GzWitness.ownedList] at hb ⊢
      rcases hb with rfl | rfl | hm
      · exact Or.inl (Or.inl (Or.inl (Or.inl rfl)))
      · exact Or.inl (Or.inl (Or.inl (Or.inr (Or.inl rfl))))
      · exact Or.inl (Or.inl (Or.inl (Or.inr (Or.inr hm))))),
    hpath_f, ⟨pblk, hpb_m, hpk_m, hpp_m, plen, hplen_m⟩, ⟨err, f11, ?_⟩, hpath_ne_gz, hmb_ne, Or.inl rfl,
    fun _ hc => by cases hc⟩
  cases hmg : gw.msg? with
  | none => rw [hmg] at hmsg_m; exact Or.inl hmsg_m
  | some mb =>
    rw [hmg] at hmsg_m; obtain ⟨ml, ⟨mblk, hmb, hmk, hmp, _, _⟩, hml, hmf⟩ := hmsg_m
    exact ⟨b2.1 (by simp [hmg]), hmf, mblk, hmb, hmk, hmp, ml, hml⟩

/-- The step of `gz_error(state, Z_OK, NULL)` from a reached state. -/
theorem gzrp_errOk_St {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0)
    {m : Mem} {os : OSState} {gw : GzWitness} {m1 : Mem} {os1 : OSState} {gw1 : GzWitness} {rv : Val}
    {m3 : Mem} {os3 : OSState}
    (hown : ∀ b ∈ gw.ownedList, (m.blocks b).isSome = true)
    (St : GzrpUSt prog gEnv m0 os0 m os gw m1 os1 gw1)
    (hpo : GzErrorCorePost prog gEnv m0 os0 m1 os1 [.ptr gw1.gzBid 0, .int .i32 0, .null] rv m3 os3) :
    GzrpUSt prog gEnv m0 os0 m os gw m3 os3 { gw1 with msg? := none } ∧
      (∀ fld fd, gzStateSchema.field? fld = some fd → fd.off + fd.sz ≤ 120 →
        readField? prog.tags m3 (.ptr gw1.gzBid 0) "gz_state" fld = readField? prog.tags m1 (.ptr gw1.gzBid 0) "gz_state" fld) := by
  obtain ⟨hst1, F1, hinv1, hg1, hb1, hb2⟩ := St
  have hgw1 := hinv1
  obtain ⟨hnd, hgz_blk, _, hmsg_m, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, f11, _, _,
    _, b2, _⟩ := hgw1
  obtain ⟨rfl, hos3, _, _, _, gbe, _, mbe?, mbe'?, hargs_e, hst_e, _, heff_e, hnull_e, hmn_e, hfr_e, _, herr_e⟩ := hpo
  subst os3; injection hargs_e with h1 hr1; subst h1; injection hst_e with hgb; subst hgb
  injection hr1 with h2 hr2; cases h2; injection hr2 with h3 _; subst h3
  obtain ⟨hmbe'_none, _⟩ := hnull_e rfl; subst hmbe'_none
  have hmbe_eq : mbe? = gw1.msg? := by
    cases hme : mbe? with
    | none =>
      cases hmg : gw1.msg? with
      | none => rfl
      | some mb0 =>
        exfalso; rw [hmg] at hmsg_m
        exact (hmn_e hme).elim (fun hn => by rw [hmsg_m.choose_spec.2.2] at hn; cases hn)
          (fun hm4 => by rw [f11] at hm4; cases hm4; exact b2.1 (by simp [hmg]) rfl)
    | some mb =>
      obtain ⟨hmf2, _, _⟩ := hfr_e mb hme
      cases hmg : gw1.msg? with
      | none => exfalso; rw [hmg] at hmsg_m; rw [hmsg_m] at hmf2; cases hmf2
      | some mb0 => rw [hmg] at hmsg_m; rw [hmsg_m.choose_spec.2.2] at hmf2; cases hmf2; rfl
  subst hmbe_eq
  have heff3 : OSLocalEffect m1 m3 os1 os1 [(gw1.gzBid, 120, 136)] (fun _ => False) (fun _ => False)
      (fun b => gw1.msg? = some b) :=
    heff_e.mono (fun _ _ hc => hc) (fun _ hc => hc) (fun _ hc => hc) (fun _ hc => by cases hc)
  obtain ⟨e3, he3, _, _, hne3, hmsg3⟩ := herr_e
  have he3_0 : e3 = 0 := hne3 rfl
  subst he3_0
  obtain ⟨hinv3, hmode3, hgz3, hstrm3⟩ := gzrp_errOk_inv h hst1.1 hinv1 hst1.2.2.2.1 hst1.2.2.1 heff3 he3 hmsg3
  have hms3 : GzStrmMsgSafe prog.tags m3 os1 gw1.gzBid := by
    intro size hs hp hmd old ho mb hmb
    refine hst1.2.2.2.2.2 size ?_ hp ?_ old ho mb ?_
    · unfold readNatField? at hs ⊢; rw [← hgz3 "size" _ (by gz_schema_field_tac) (by decide)]; exact hs
    · unfold readIntField? at hmd ⊢; rw [← hgz3 "mode" _ (by gz_schema_field_tac) (by decide)]; exact hmd
    · rw [← hstrm3 "msg" _ (by gz_schema_field_tac)]; exact hmb
  have F13 := gzrp_frozenStep_clearMsg hst1 heff3
    (fun b ⟨r, hr, hrx⟩ => by simp only [List.mem_singleton] at hr; subst hr; rw [← hrx]; simp [GzWitness.ownedList])
    hinv3 hmode3 hms3
  exact ⟨⟨gzrd_stepPre_of_post F13.1, frozenGzReadStepPost_trans hown F1 F13, hinv3, hg1, hb1, hb2⟩, hgz3⟩

end Zlib.Proof.GzreadPub

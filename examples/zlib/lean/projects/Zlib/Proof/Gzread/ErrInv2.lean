import Zlib.Proof.Gzread.ErrStr

/-! # `gz_load` error exit: the `gz_error` step (`Zlib.Proof.GzreadErrInv2`) -/

namespace Zlib.Proof
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof.GzlibCore
set_option maxRecDepth 200000

theorem gw_nodup_set_msg {gw : GzWitness} {mb' : BlockId}
    (hnd : ({ gw with msg? := none } : GzWitness).ownedList.Nodup)
    (hfr : mb' ∉ ({ gw with msg? := none } : GzWitness).ownedList) :
    ({ gw with msg? := some mb' } : GzWitness).ownedList.Nodup := by
  dsimp only [GzWitness.ownedList] at hnd hfr ⊢
  simp only [Option.toList_some, Option.toList_none, List.nil_append, List.cons_append] at hnd hfr ⊢
  exact (((List.Perm.swap _ _ _).cons _).trans (List.Perm.swap _ _ _)).nodup_iff.mpr (List.nodup_cons.mpr ⟨hfr, hnd⟩)

theorem gzErr_after_gzError {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0)
    {m'' m3 : Mem} {os'' os3 : OSState} {gw : GzWitness} {ev : BitVec 32} {sb : BlockId} {rv : Val}
    (hlib : LibGlobalsOk prog gEnv m0 os0 m'' os'') (hinv : GzStateInvBase false true true prog.tags gEnv m'' gw)
    (hfresh : HeapBlocksFreshFromLib m0 os0 gw.ownedList)
    (hmode : readIntField? prog.tags m'' (.ptr gw.gzBid 0) "gz_state" "mode" = some 7247)
    (hev : ev.toInt ≠ 0)
    (hG : GzErrorCorePost prog gEnv m0 os0 m'' os'' [.ptr gw.gzBid 0, .int .i32 ev, .ptr sb 0] rv m3 os3)
    (hevr : -5 ≤ ev.toInt ∧ ev.toInt ≤ 0 := by decide) :
    ∃ nm : Option BlockId, os3 = os'' ∧
      OSLocalEffect m'' m3 os'' os'' [(gw.gzBid, 120, 136)] (fun _ => False) (fun b => nm = some b)
        (fun b => gw.msg? = some b) ∧
      GzStateInvBase false true true prog.tags gEnv m3 { gw with msg? := nm } ∧
      (match nm with
       | none => True
       | some mb' => (m''.blocks mb').isNone = true ∧ (m0.blocks mb').isNone = true ∧ mb' ≠ os0.errnoBlk) ∧
      (∃ e', readIntField? prog.tags m3 (.ptr gw.gzBid 0) "gz_state" "err" = some e' ∧ e' ≠ 0) ∧
      (∀ fld fd, gzStateSchema.field? fld = some fd → (136 ≤ fd.off ∨ fd.off + fd.sz ≤ 120) →
        readField? prog.tags m3 (.ptr gw.gzBid 0) "gz_state" fld = readField? prog.tags m'' (.ptr gw.gzBid 0) "gz_state" fld) ∧
      (∀ fld fd, zStreamSchema.field? fld = some fd →
        readField? prog.tags m3 (.ptr gw.gzBid 136) "z_stream_s" fld = readField? prog.tags m'' (.ptr gw.gzBid 136) "z_stream_s" fld) ∧
      (∀ fld, fld ∈ (["have", "next", "pos"] : List String) →
        readField? prog.tags m3 (.ptr gw.gzBid 0) "gzFile_s" fld = readField? prog.tags m'' (.ptr gw.gzBid 0) "gzFile_s" fld) := by
  have hinv0 := hinv
  rcases hG with ⟨_, hos3, statePtr, errVal, msgArg, gzB, pB, msgBid?, msgBid'?, hargs, hst, _, heff, _, hmn, hfr, hmb', herr3⟩
  simp only [List.cons.injEq, and_true] at hargs
  obtain ⟨rfl, hev', rfl⟩ := hargs
  cases hev'
  cases hst
  rcases hinv with ⟨hnd, ⟨gzBlk, hgz_m, hgz_k, hgz_p, hgz_sz, hgz_al⟩, _, hmsg_m,
    mode, fd, size, want, direct, again, past, level, strat, skip, err, xHave, xPos,
    f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13,
    b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, hmr, hmw, hsz0, hread, hwrite⟩
  -- the freed message is the witness's message
  have hmsgeq : msgBid? = gw.msg? := by
    cases hgm : gw.msg? with
    | none =>
      cases hmb : msgBid? with
      | none => rfl
      | some mb =>
        obtain ⟨hmf, _⟩ := hfr mb hmb
        rw [hgm] at hmsg_m; rw [hmsg_m] at hmf; cases hmf
    | some mb =>
      rw [hgm] at hmsg_m
      obtain ⟨mlen, _, _, hmf⟩ := hmsg_m
      cases hmb : msgBid? with
      | none =>
        rcases hmn hmb with h1 | h1
        · rw [hmf] at h1; cases h1
        · rw [f11] at h1; cases h1; exact absurd rfl (b2.1 (by simp [hgm]))
      | some mb2 =>
        obtain ⟨hmf2, _⟩ := hfr mb2 hmb
        rw [hmf] at hmf2; cases hmf2; rfl
  rw [hmsgeq] at heff hfr hmb'
  have hgz_ne_err : gw.gzBid ≠ os''.errnoBlk := by
    rw [hlib.2.2.errnoBlkEq]; exact (hfresh gw.gzBid (by simp [GzWitness.ownedList])).2
  have hgz_nf : ¬ gw.msg? = some gw.gzBid := fun hm => by
    dsimp only [GzWitness.ownedList] at hnd; rw [hm] at hnd
    simp only [Option.toList_some, List.cons_append] at hnd; exact (List.nodup_cons.mp hnd).1 (by simp)
  have hpG : ∀ fld fd, gzStateSchema.field? fld = some fd → (136 ≤ fd.off ∨ fd.off + fd.sz ≤ 120) →
      readField? prog.tags m3 (.ptr gw.gzBid 0) "gz_state" fld = readField? prog.tags m'' (.ptr gw.gzBid 0) "gz_state" fld :=
    fun _ _ hf hd => readField?_gz_of_osLocalEffect h heff hgz_m hgz_ne_err hgz_nf (fun _ => rfl) hf
      (fun r hr _ => by simp only [List.mem_singleton] at hr; subst hr; dsimp only; omega)
  have hpS : ∀ fld fd, zStreamSchema.field? fld = some fd →
      readField? prog.tags m3 (.ptr gw.gzBid 136) "z_stream_s" fld = readField? prog.tags m'' (.ptr gw.gzBid 136) "z_stream_s" fld :=
    fun _ _ hf => readField?_strm_of_osLocalEffect h heff hgz_m hgz_ne_err hgz_nf (fun _ => rfl) hf
      (fun r hr _ => by simp only [List.mem_singleton] at hr; subst hr; dsimp only; omega)
  have hpX : ∀ fld, fld ∈ (["have", "next", "pos"] : List String) →
      readField? prog.tags m3 (.ptr gw.gzBid 0) "gzFile_s" fld = readField? prog.tags m'' (.ptr gw.gzBid 0) "gzFile_s" fld := by
    intro fld hmem; unfold readField?; simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl
    · rw [h.base.prog_tags_eq, fieldLayout_gzFile_s_have, ← h.base.prog_tags_eq]; simp only [bind, Option.bind, Int64.toInt_zero, Int.zero_add]
      exact readVal_eq_of_osLocalEffect_ranges heff hgz_m hgz_ne_err hgz_nf (fun _ => rfl) (by decide) (fun r hr _ => by simp only [List.mem_singleton] at hr; subst hr; exact Or.inr (by dsimp only; rw [sizeofTy_int]; decide))
    · rw [h.base.prog_tags_eq, fieldLayout_gzFile_s_next, ← h.base.prog_tags_eq]; simp only [bind, Option.bind, Int64.toInt_zero, Int.zero_add]
      exact readVal_eq_of_osLocalEffect_ranges heff hgz_m hgz_ne_err hgz_nf (fun _ => rfl) (by decide) (fun r hr _ => by simp only [List.mem_singleton] at hr; subst hr; exact Or.inr (by dsimp only; rw [sizeofTy_ptr]; decide))
    · rw [h.base.prog_tags_eq, fieldLayout_gzFile_s_pos, ← h.base.prog_tags_eq]; simp only [bind, Option.bind, Int64.toInt_zero, Int.zero_add]
      exact readVal_eq_of_osLocalEffect_ranges heff hgz_m hgz_ne_err hgz_nf (fun _ => rfl) (by decide) (fun r hr _ => by simp only [List.mem_singleton] at hr; subst hr; exact Or.inr (by dsimp only; rw [← sizeofTy_unqual]; change _ + sizeofTy _ (.int .i64) ≤ _; rw [sizeofTy_int]; decide))
  obtain ⟨e', he', hs1, hs2, _, hms⟩ := herr3
  have he'ne : e' ≠ 0 := by
    cases hn : msgBid'? with
    | none =>
      rcases hs2 hn with h1 | h1
      · rw [h1]; exact hev
      · rw [h1]; decide
    | some _ => rw [(hs1 (by simp [hn])).1]; exact hev
  have herng : -5 ≤ e' ∧ e' ≤ 0 := by
    cases hn : msgBid'? with
    | none =>
      rcases hs2 hn with h1 | h1
      · rw [h1]; exact hevr
      · rw [h1]; decide
    | some _ => rw [(hs1 (by simp [hn])).1]; exact hevr
  have hxh : readNatField? prog.tags m3 (.ptr gw.gzBid 0) "gzFile_s" "have" = some xHave :=
    readNatField?_of_field_eq (hpX "have" (by simp)) f12
  have hxp : readIntField? prog.tags m3 (.ptr gw.gzBid 0) "gzFile_s" "pos" = some xPos :=
    readIntField?_of_field_eq (hpX "pos" (by simp)) f13
  have hav : ∀ n, readNatField? prog.tags m'' (.ptr gw.gzBid 136) "z_stream_s" "avail_in" = some n →
      readNatField? prog.tags m3 (.ptr gw.gzBid 136) "z_stream_s" "avail_in" = some n :=
    fun n hn => readNatField?_of_field_eq (hpS "avail_in" _ (by gz_schema_field_tac)) hn
  have hnd' : ({ gw with msg? := msgBid'? } : GzWitness).ownedList.Nodup := by
    cases hn : msgBid'? with
    | none => exact gw_nodup_clear_msg hnd
    | some mb' =>
      rw [hn] at hmb'
      obtain ⟨hn_m, _⟩ := hmb'
      refine gw_nodup_set_msg (gw_nodup_clear_msg hnd) (fun hmem => ?_)
      have hsub : (({ gw with msg? := none } : GzWitness).ownedList).Sublist gw.ownedList := by
        dsimp only [GzWitness.ownedList]
        exact ((((List.nil_sublist _).append (List.Sublist.refl _)).append (List.Sublist.refl _)).append
          (List.Sublist.refl _)).cons_cons _ |>.cons_cons _
      have hmem' : mb' ∈ gw.ownedList := hsub.subset hmem
      obtain ⟨blk, hblk, _⟩ := hinv0.owned_heap mb' hmem'
      rw [hblk] at hn_m; cases hn_m
  have hmsg' : GzMsgOk prog.tags m3 gw.gzBid msgBid'? := by
    cases hn : msgBid'? with
    | none => rw [hn] at hms; exact hms
    | some mb' =>
      rw [hn] at hms hmb'
      obtain ⟨_, _, _, _, _, _, mblk', hb', hk', hp', ml', hsl'⟩ := hmb'
      obtain ⟨blk2, hb2, _, hlt, _⟩ := strlenAt_spec hsl'
      rw [hb'] at hb2; cases hb2
      exact ⟨ml', ⟨mblk', hb', hk', hp', by simp at hlt; omega, mblk'.alignPos⟩, hsl', hms⟩
  have hinv3 := gzStateInvBase_of_gz_mut_msg (tP := false) (herr_rng' := herng) (nm := msgBid'?) (fr := fun b => gw.msg? = some b)
    (past' := past) (skip' := skip) (err' := e') (xPos' := xPos) (wantN := want) (xHaveN := xHave)
    h hlib hinv0 hfresh heff (fun _ h => h) rfl (fun r hr => by simp only [List.mem_singleton] at hr; subst hr; rfl)
    (fun r hr => by simp only [List.mem_singleton] at hr; subst hr; dsimp only; omega)
    (readNatField?_of_field_eq (hpG "want" _ (by gz_schema_field_tac) (by decide)) f4)
    (readIntField?_of_field_eq (hpG "past" _ (by gz_schema_field_tac) (by decide)) f7)
    (readIntField?_of_field_eq (hpG "skip" _ (by gz_schema_field_tac) (by decide)) f10)
    he' hxh hxp
    (fun hm7 => by
      obtain ⟨_, _, _, eof0, _, _, _, heof0, _⟩ := hmr (by rw [hm7] at f1; cases f1; rfl)
      exact ⟨eof0, readIntField?_of_field_eq (hpG "eof" _ (by gz_schema_field_tac) (by decide)) heof0, Or.inr heof0⟩)
    hmsg' (fun hs => (hs1 hs).2) hnd' b3 b4 (fun sz hsz => by rw [f3] at hsz; cases hsz; exact b5)
    ⟨b6, b7, b8, b9, fun hm => b10 (by rw [hm] at f1; cases f1; rfl)⟩
    (fun hsz => by
      rw [f3] at hsz; cases hsz
      obtain ⟨_, _, _, hx0, _, hav0, _⟩ := hsz0 rfl
      exact ⟨hx0, hav _ hav0⟩)
    (fun sz hsz hpos hm7 => by
      rw [f3] at hsz; cases hsz
      have hm7' : mode = 7247 := by rw [hm7] at f1; cases f1; rfl
      obtain ⟨_, inBid, outBid, iw, inBlk, outBlk, _, houtw, _, _, _, _, _, _, _, hout_m, _, _, _, _, _, _, _, _, _, _, hx⟩ :=
        hread ⟨hpos, hm7'⟩
      obtain ⟨hxle, hxn⟩ := hx rfl
      refine ⟨Or.inl (fun r hr => by simp only [List.mem_singleton] at hr; subst hr; dsimp only; omega), hxle, ?_⟩
      rcases hxn with h0 | ⟨xOff, hnx, hxo, hby⟩
      · exact Or.inl h0
      · refine Or.inr fun ob oblk hob hobm => ?_
        rw [houtw] at hob; cases hob; rw [hout_m] at hobm; cases hobm
        exact ⟨xOff, by rw [hpX "next" (by simp)]; exact hnx, hxo, hby⟩)
    (fun sz hsz hpos hm3 => by
      rw [hmode] at hm3; cases hm3)
  exact ⟨msgBid'?, hos3, heff, hinv3, by cases hn : msgBid'? with
      | none => trivial
      | some mb' => rw [hn] at hmb'; exact ⟨hmb'.1, hmb'.2.1, hmb'.2.2.1⟩,
    ⟨e', he', he'ne⟩, hpG, hpS, hpX⟩

end Zlib.Proof

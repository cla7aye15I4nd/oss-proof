import Zlib.Proof.Gzwrite.Init.Top
import Zlib.Proof.Inffast.Ctx

/-! # `gz_init`: the shared `gz_error(state, Z_MEM_ERROR, "out of memory"); return -1` post
(`Zlib.Proof.GzwriteInitErr`)

`gzInitErrRet`: from a `GZ_WRITE` handle with `size = 0` and any effect confined to the `in` / `out` fields
of `gz_state` (bytes `[48, 64)`), the `gz_error` core pre holds after the literal is allocated and
`return -1` meets the frozen `gz_init` post (witness `{gw with msg? := none}`). -/

namespace Zlib.Proof
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzwrite Zlib.Proof.GzlibCore
set_option maxRecDepth 200000

theorem gzw_mem_clear_msg {gw : GzWitness} {b : BlockId}
    (h : b ∈ ({ gw with msg? := none } : GzWitness).ownedList) : b ∈ gw.ownedList := by
  dsimp only [GzWitness.ownedList] at h ⊢
  rcases List.mem_cons.mp h with h | h
  · exact h ▸ List.mem_cons_self
  rcases List.mem_cons.mp h with h | h
  · exact List.mem_cons_of_mem _ (h ▸ List.mem_cons_self)
  refine List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ?_)
  rcases List.mem_append.mp h with hx | hx
  · rcases List.mem_append.mp hx with hx | hx
    · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (by simpa using hx)))
    · exact List.mem_append_left _ (List.mem_append_right _ hx)
  · exact List.mem_append_right _ hx

theorem gzw_msg_of_not_clear {gw : GzWitness} {b : BlockId} (h1 : b ∈ gw.ownedList)
    (h2 : b ∉ ({ gw with msg? := none } : GzWitness).ownedList) : gw.msg? = some b := by
  refine Classical.byContradiction fun hne => h2 ?_
  dsimp only [GzWitness.ownedList] at h1 ⊢
  rcases List.mem_cons.mp h1 with h | h
  · exact h ▸ List.mem_cons_self
  rcases List.mem_cons.mp h with h | h
  · exact List.mem_cons_of_mem _ (h ▸ List.mem_cons_self)
  refine List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ?_)
  rcases List.mem_append.mp h with hx | hx
  · rcases List.mem_append.mp hx with hx | hx
    · rcases List.mem_append.mp hx with hx | hx
      · exact absurd (Option.mem_toList.mp hx) hne
      · exact List.mem_append_left _ (List.mem_append_left _ (by simpa using hx))
    · exact List.mem_append_left _ (List.mem_append_right _ hx)
  · exact List.mem_append_right _ hx

theorem gzInitErrRet {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) {m : Mem} {os : OSState} {gw : GzWitness} {m'' : Mem}
    {L0 : List (BlockId × Nat × Nat)}
    (hlib : LibGlobalsOk prog gEnv m0 os0 m os) (hinv : GzStateInvBase true true true prog.tags gEnv m gw)
    (hmode : readIntField? prog.tags m (.ptr gw.gzBid 0) "gz_state" "mode" = some 31153)
    (hfresh : HeapBlocksFreshFromLib m0 os0 gw.ownedList)
    (hstr : OsStrerrorValid m0 m os (fun b => b ∈ gw.ownedList))
    (hsize0 : readNatField? prog.tags m (.ptr gw.gzBid 0) "gz_state" "size" = some 0)
    (heff0 : OSLocalEffect m m'' os os L0 (fun _ => False) (fun _ => False) (fun _ => False))
    (hL0 : ∀ r ∈ L0, r.1 = gw.gzBid ∧ 48 ≤ r.2.1 ∧ r.2.2 ≤ 64)
    (sb : BlockId) (hle : m''.nextBlock ≤ sb) (base : UInt64) :
    GzErrorCorePre prog gEnv m0 os0 (gzwOomMem m'' sb hle base) os
        [.ptr gw.gzBid 0, .int .i32 (BitVec.ofInt 32 (-4)), .ptr sb 0] ∧
      ∀ rv m2 os2, GzErrorCorePost prog gEnv m0 os0 (gzwOomMem m'' sb hle base) os
        [.ptr gw.gzBid 0, .int .i32 (BitVec.ofInt 32 (-4)), .ptr sb 0] rv m2 os2 →
        FrozenGzInitPostC prog gEnv m0 os0 m os [.ptr gw.gzBid 0] (.int .i32 (BitVec.ofInt 32 (-1))) m2 os2 := by
  have hPRE : GzWriteStepPre prog gEnv m0 os0 m os gw := ⟨hlib, hinv, hmode, hfresh, hstr, gzStrmMsgSafe_of_write hmode⟩
  have hgz_own : gw.gzBid ∈ gw.ownedList := by simp [GzWitness.ownedList]
  have hpath_own : gw.pathBid ∈ gw.ownedList := by simp [GzWitness.ownedList]
  have hnd := hinv.1
  have howned := hinv.owned_heap
  have hpgz : gw.pathBid ≠ gw.gzBid := fun heq => by
    dsimp only [GzWitness.ownedList] at hnd; exact (List.nodup_cons.mp hnd).1 (by simp [heq])
  obtain ⟨gzBlk, hgzb, hgzk, hgzp, hgzsz, hgzal⟩ := hinv.2.1
  have hne_err : gw.gzBid ≠ os.errnoBlk := by rw [hlib.2.2.errnoBlkEq]; exact (hfresh _ hgz_own).2
  have hne_err_of : ∀ b, b ∈ gw.ownedList → b ≠ os.errnoBlk := fun b hb e =>
    (hfresh b hb).2 (e.trans hlib.2.2.errnoBlkEq)
  obtain ⟨plen, ⟨pblk, hpb, hpk, hpp, hpsz, hpal⟩, hplen, hpath⟩ := hinv.2.2.1
  have hro := allocAt_strLit_roExt hle base "out of memory" (by decide)
  have heffA : OSLocalEffect m (gzwOomMem m'' sb hle base) os os L0 (fun _ => False)
      (fun _ => False) (fun _ => False) := heff0.step_roExt_same hro
  have hT0 : ∀ x, TouchesBlock L0 x → x = gw.gzBid := fun x ⟨r, hr, hrx⟩ => hrx.symm.trans (hL0 r hr).1
  have hpres1 : ∀ b, (m.blocks b).isSome = true → b ≠ gw.gzBid → b ≠ os.errnoBlk →
      (gzwOomMem m'' sb hle base).blocks b = m.blocks b := fun b hs hng hne =>
    heffA.2.2.2.2.1 b hs (fun ht => hng (hT0 _ ht)) id id hne (fun _ => rfl)
  have hG1 : ∀ fld fd, gzStateSchema.field? fld = some fd → (fd.off + fd.sz ≤ 48 ∨ 64 ≤ fd.off) →
      readField? prog.tags (gzwOomMem m'' sb hle base) (.ptr gw.gzBid 0) "gz_state" fld =
        readField? prog.tags m (.ptr gw.gzBid 0) "gz_state" fld :=
    fun fld fd hf hc => readField?_gz_of_osLocalEffect h heffA hgzb hne_err id (fun _ => rfl) hf
      (fun r hr _ => by obtain ⟨_, h1, h2⟩ := hL0 r hr; (try dsimp only); omega)
  -- the `gz_error` core pre
  have hlib1 : LibGlobalsOk prog gEnv m0 os0 (gzwOomMem m'' sb hle base) os := OSLocalEffect.to_libGlobalsOk hlib heffA
    (fun b hm0 _ => ⟨fun ht => (by
        have hb := hT0 _ ht; subst hb
        have h1 := (hfresh _ hgz_own).1; rw [Option.isNone_iff_eq_none] at h1; rw [h1] at hm0; cases hm0),
      id, id, fun _ => rfl⟩) (fun _ => rfl)
  obtain ⟨gzB'', hgz'', hmeta''⟩ : ∃ blk', m''.blocks gw.gzBid = some blk' ∧ BlockMetaEq gzBlk blk' := by
    by_cases ht : TouchesBlock L0 gw.gzBid
    · obtain ⟨blk', hb', hm', _⟩ := heff0.2.2.2.2.2.1 gw.gzBid gzBlk hgzb hne_err (Or.inl ht) id (fun _ => rfl)
      exact ⟨blk', hb', hm'⟩
    · exact ⟨gzBlk, (heff0.2.2.2.2.1 _ (by simp [hgzb]) ht id id hne_err (fun _ => rfl)).trans hgzb, BlockMetaEq.refl _⟩
  have hgz1 : (gzwOomMem m'' sb hle base).blocks gw.gzBid = m''.blocks gw.gzBid := hro.2.1 _ (mem_lt_nextBlock hgz'')
  have hlt : ∀ b, (m''.blocks b).isSome = true → b ≠ sb := fun b hb e => by
    obtain ⟨bk, hbk⟩ := Option.isSome_iff_exists.mp hb
    have hlt0 := mem_lt_nextBlock hbk; rw [e] at hlt0; exact absurd hle (Nat.not_le.mpr hlt0)
  have hpres0 : ∀ b, (m.blocks b).isSome = true → b ≠ gw.gzBid → b ≠ os.errnoBlk → m''.blocks b = m.blocks b :=
    fun b hs hng hne => heff0.2.2.2.2.1 b hs (fun ht => hng (hT0 _ ht)) id id hne (fun _ => rfl)
  have hmsg_ne : ∀ mb, gw.msg? = some mb → mb ≠ gw.gzBid ∧ mb ≠ gw.pathBid := fun mb hmg => by
    have hnd' := hnd
    dsimp only [GzWitness.ownedList] at hnd'; rw [hmg] at hnd'; simp only [Option.toList_some, List.cons_append] at hnd'
    rcases List.nodup_cons.mp hnd' with ⟨h1, hnd1⟩; rcases List.nodup_cons.mp hnd1 with ⟨h2, _⟩
    exact ⟨fun heq => h1 (by simp [heq]), fun heq => h2 (by simp [heq])⟩
  have hmsg_own : ∀ mb, gw.msg? = some mb → mb ∈ gw.ownedList := fun mb hmg => by simp [GzWitness.ownedList, hmg]
  rcases hinv with ⟨_, _, _, hmsg, mode, fd, size, want, direct, again, past, level, strat, skip, err, xHave, xPos,
    f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, _, hmw, hsz0, _, _⟩
  rw [hmode] at f1; cases f1
  rw [hsize0] at f3; cases f3
  obtain ⟨hin0, hout0, hst0, hxh0, hag0, hav0, hdirr, hdirw⟩ := hsz0 rfl
  refine ⟨⟨hlib1, .ptr gw.gzBid 0, BitVec.ofInt 32 (-4), .ptr sb 0, gw.gzBid, gw.pathBid, gw.msg?, rfl, rfl,
    ⟨gzB'', hgz1.trans hgz'', hmeta''.2.2.2.1.trans hgzk, hmeta''.2.2.1.trans hgzp, by rw [hmeta''.1]; exact hgzsz,
      by rw [hmeta''.2.1]; exact hgzal⟩,
    fun b hb => hfresh b (by
      rcases List.mem_cons.mp hb with rfl | hb
      · exact hgz_own
      rcases List.mem_cons.mp hb with rfl | hb
      · exact hpath_own
      cases hmg : gw.msg? with
      | none => rw [hmg] at hb; cases hb
      | some mb => rw [hmg] at hb; simp only [Option.toList_some, List.mem_singleton] at hb; subst hb
                   simp [GzWitness.ownedList, hmg]),
    by rw [hG1 "path" _ (by gz_schema_field_tac) (by decide)]; exact hpath,
    ⟨pblk, (hpres1 _ (by simp [hpb]) hpgz (hne_err_of _ hpath_own)).trans hpb, hpk, hpp, plen,
      by rw [strlenAt_congr_block (hpres1 _ (by simp [hpb]) hpgz (hne_err_of _ hpath_own)) hplen]⟩,
    ?_, hpgz, ?_, Or.inr ⟨sb, 0, _, rfl, strlenAt_allocAt_strLit hle base "out of memory" (by decide) (by decide)⟩, ?_⟩, ?_⟩
  · refine ⟨err, by unfold readIntField?; rw [hG1 "err" _ (by gz_schema_field_tac) (by decide)]; exact f11, ?_⟩
    cases hmg : gw.msg? with
    | none => rw [hmg] at hmsg; exact Or.inl (by rw [hG1 "msg" _ (by gz_schema_field_tac) (by decide)]; exact hmsg)
    | some mb =>
      rw [hmg] at hmsg
      obtain ⟨mlen, ⟨mblk, hmb, hmk, hmp, _, _⟩, hml, hmf⟩ := hmsg
      have hpr := hpres1 mb (by simp [hmb]) (hmsg_ne mb hmg).1 (hne_err_of mb (hmsg_own mb hmg))
      exact ⟨b2.1 (by simp [hmg]), by rw [hG1 "msg" _ (by gz_schema_field_tac) (by decide)]; exact hmf,
        mblk, hpr.trans hmb, hmk, hmp, mlen, by rw [strlenAt_congr_block hpr hml]⟩
  · exact hmsg_ne
  · intro b hb hbad
    simp only [PtrBlock, Option.some.injEq] at hb; subst hb
    rcases hbad with e | e | e | e
    · exact hlt _ (by rw [e, hgz'']; rfl) rfl
    · exact hlt _ (by rw [e, hpres0 _ (by simp [hpb]) hpgz (hne_err_of _ hpath_own), hpb]; rfl) rfl
    · have hm := hmsg; rw [e] at hm
      obtain ⟨mlen, ⟨mblk, hmb, _⟩, _⟩ := hm
      exact hlt _ (by rw [hpres0 _ (by simp [hmb]) (hmsg_ne _ e).1 (hne_err_of _ (hmsg_own _ e)), hmb]; rfl) rfl
    · obtain ⟨eb, heb, _⟩ := hlib.2.2.errnoValid
      obtain ⟨eb', heb', _, _⟩ := heff0.2.2.2.2.2.2.1 eb heb id (fun _ => rfl)
      exact hlt _ (by rw [e, heb']; rfl) rfl
  · intro rv m2 os2 hpo2
    obtain ⟨_, hos2, st, ev, ma, gzB, _, mb?, mb'?, hargs2, hst2, _, heffE, _, hmnone, hmsome, _, herr'⟩ := hpo2
    subst os2
    simp only [List.cons.injEq, and_true] at hargs2
    obtain ⟨h1, h2, h3⟩ := hargs2
    subst h1 h3
    cases h2
    injection hst2 with hgzB _
    subst hgzB
    obtain ⟨e', herr2, hsome', hnone', _, hmsgf⟩ := herr'
    have hev : (BitVec.ofInt 32 (-4)).toInt = -4 := by decide
    have hmb'none : mb'? = none := by
      cases hc : mb'? with
      | none => rfl
      | some _ => exfalso; obtain ⟨he1, he2⟩ := hsome' (by simp [hc]); rw [hev] at he1; exact he2 he1
    subst hmb'none
    have he' : e' = -4 := by
      rcases hnone' rfl with h | h
      · rw [hev] at h; exact h
      · exact h
    have hmsgm1 : readField? prog.tags (gzwOomMem m'' sb hle base) (.ptr gw.gzBid 0) "gz_state" "msg" =
        readField? prog.tags m (.ptr gw.gzBid 0) "gz_state" "msg" := hG1 "msg" _ (by gz_schema_field_tac) (by decide)
    have herrm1 : readIntField? prog.tags (gzwOomMem m'' sb hle base) (.ptr gw.gzBid 0) "gz_state" "err" = some err := by
      unfold readIntField?; rw [hG1 "err" _ (by gz_schema_field_tac) (by decide)]; exact f11
    have hmbq : mb? = gw.msg? := by
      cases hmg : gw.msg? with
      | none =>
        rw [hmg] at hmsg
        cases hc : mb? with
        | none => rfl
        | some x => have := (hmsome x hc).1; rw [hmsgm1, hmsg] at this; cases this
      | some mb =>
        rw [hmg] at hmsg
        obtain ⟨_, _, _, hmf⟩ := hmsg
        cases hc : mb? with
        | none =>
          rcases hmnone hc with h0 | h0
          · rw [hmsgm1, hmf] at h0; cases h0
          · rw [herrm1] at h0; cases h0; exact absurd rfl (b2.1 (by simp [hmg]))
        | some x => have := (hmsome x hc).1; rw [hmsgm1, hmf] at this; cases this; rfl
    subst hmbq
    let L : List (BlockId × Nat × Nat) := L0 ++ [(gw.gzBid, 120, 136)]
    have hLb : ∀ r ∈ L, r.1 = gw.gzBid ∧ ((48 ≤ r.2.1 ∧ r.2.2 ≤ 64) ∨ (r.2.1 = 120 ∧ r.2.2 = 136)) := by
      intro r hr
      rcases List.mem_append.mp hr with hr | hr
      · obtain ⟨h1, h2, h3⟩ := hL0 r hr; exact ⟨h1, Or.inl ⟨h2, h3⟩⟩
      · simp only [List.mem_singleton] at hr; subst hr; exact ⟨rfl, Or.inr ⟨rfl, rfl⟩⟩
    have heff : OSLocalEffect m m2 os os L (fun _ => False) (fun _ => False)
        (fun b => False ∨ (gw.msg? = some b ∧ (m.blocks b).isSome = true)) :=
      (heffA.trans heffE).mono (fun _ _ h => h) (fun _ h => h)
        (fun _ h => by rcases h with h | h | ⟨_, h⟩ <;> exact h.elim)
        (fun _ h => by rcases h with ⟨h, _⟩ | h <;> cases h)
    have hL : ∀ x, TouchesBlock L x → x = gw.gzBid := by
      rintro x ⟨r, hr, hrx⟩
      exact hrx.symm.trans (hLb r hr).1
    have hF_own : ∀ b, (False ∨ (gw.msg? = some b ∧ (m.blocks b).isSome = true)) → b ∈ gw.ownedList := by
      rintro b (h | ⟨h, _⟩); · exact h.elim
      · exact hmsg_own b h
    have hnfgz : ¬ (False ∨ (gw.msg? = some gw.gzBid ∧ (m.blocks gw.gzBid).isSome = true)) := by
      rintro (h | ⟨h, _⟩); · exact h
      · exact (hmsg_ne _ h).1 rfl
    have hG2 : ∀ fld fd, gzStateSchema.field? fld = some fd → (fd.off + fd.sz ≤ 48 ∨ (64 ≤ fd.off ∧ fd.off + fd.sz ≤ 120)) →
        readField? prog.tags m2 (.ptr gw.gzBid 0) "gz_state" fld = readField? prog.tags m (.ptr gw.gzBid 0) "gz_state" fld :=
      fun fld fd hf hc => readField?_gz_of_osLocalEffect h heff hgzb hne_err hnfgz (fun _ => rfl) hf
        (fun r hr _ => by
          obtain ⟨_, hb⟩ := hLb r hr
          rcases hb with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> ((try dsimp only); omega))
    have hS2 : ∀ fld fd, zStreamSchema.field? fld = some fd →
        readField? prog.tags m2 (.ptr gw.gzBid 136) "z_stream_s" fld = readField? prog.tags m (.ptr gw.gzBid 136) "z_stream_s" fld :=
      fun fld fd hf => readField?_strm_of_osLocalEffect h heff hgzb hne_err hnfgz (fun _ => rfl) hf
        (fun r hr _ => by
          obtain ⟨_, hb⟩ := hLb r hr
          rcases hb with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> ((try dsimp only); omega))
    have h8 : sizeofTy prog.tags (.typedef "z_off64_t" (.int .i64)) = 8 := by
      rw [← sizeofTy_unqual]; show sizeofTy prog.tags (.int .i64) = 8; rw [sizeofTy_int]; rfl
    have hXh : readField? prog.tags m2 (.ptr gw.gzBid 0) "gzFile_s" "have" = readField? prog.tags m (.ptr gw.gzBid 0) "gzFile_s" "have" :=
      readField?_eq_of_osLocalEffect_ranges heff hgzb hne_err hnfgz (fun _ => rfl)
        (h.base.prog_tags_eq ▸ fieldLayout_gzFile_s_have) (by decide) (fun r hr _ => by
          obtain ⟨_, hb⟩ := hLb r hr
          rw [sizeofTy_int]
          rcases hb with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> (right; change 0 + 4 ≤ _; omega))
    have hXp : readField? prog.tags m2 (.ptr gw.gzBid 0) "gzFile_s" "pos" = readField? prog.tags m (.ptr gw.gzBid 0) "gzFile_s" "pos" :=
      readField?_eq_of_osLocalEffect_ranges heff hgzb hne_err hnfgz (fun _ => rfl)
        (h.base.prog_tags_eq ▸ fieldLayout_gzFile_s_pos) (by decide) (fun r hr _ => by
          obtain ⟨_, hb⟩ := hLb r hr
          rw [h8]
          rcases hb with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> (right; change 16 + 8 ≤ _; omega))
    have rI : ∀ fld fd, gzStateSchema.field? fld = some fd → (fd.off + fd.sz ≤ 48 ∨ (64 ≤ fd.off ∧ fd.off + fd.sz ≤ 120)) →
        ∀ z, readIntField? prog.tags m (.ptr gw.gzBid 0) "gz_state" fld = some z →
        readIntField? prog.tags m2 (.ptr gw.gzBid 0) "gz_state" fld = some z := fun fld fd hf hc z hz => by
      unfold readIntField? at *; rw [hG2 fld fd hf hc]; exact hz
    have rN : ∀ fld fd, gzStateSchema.field? fld = some fd → (fd.off + fd.sz ≤ 48 ∨ (64 ≤ fd.off ∧ fd.off + fd.sz ≤ 120)) →
        ∀ z, readNatField? prog.tags m (.ptr gw.gzBid 0) "gz_state" fld = some z →
        readNatField? prog.tags m2 (.ptr gw.gzBid 0) "gz_state" fld = some z := fun fld fd hf hc z hz => by
      unfold readNatField? at *; rw [hG2 fld fd hf hc]; exact hz
    have hpres2 : ∀ b, (m.blocks b).isSome = true → b ≠ gw.gzBid → b ≠ os.errnoBlk → gw.msg? ≠ some b →
        m2.blocks b = m.blocks b := fun b hs hng hne hnm =>
      heff.2.2.2.2.1 b hs (fun ht => hng (hL _ ht)) id (by rintro (h | ⟨h, _⟩); exact h; exact hnm h) hne (fun _ => rfl)
    obtain ⟨gzB2, hgz2, hmeta2, _⟩ := heff.2.2.2.2.2.1 gw.gzBid gzBlk hgzb hne_err (Or.inl ⟨(gw.gzBid, 120, 136), List.mem_append_right _ (.head _), rfl⟩) hnfgz
      (fun _ => rfl)
    have hmode2 : readIntField? prog.tags m2 (.ptr gw.gzBid 0) "gz_state" "mode" = some 31153 :=
      rI "mode" _ (by gz_schema_field_tac) (by decide) _ hmode
    let gw2 : GzWitness := { gw with msg? := none }
    have hpa2 := hpres2 _ (by simp [hpb]) hpgz (hne_err_of _ hpath_own) (fun h => (hmsg_ne _ h).2 rfl)
    have hinv2 : GzStateInvBase true true true prog.tags gEnv m2 gw2 := by
      refine ⟨gw_nodup_clear_msg hnd, ⟨gzB2, hgz2, hmeta2.2.2.2.1.trans hgzk, hmeta2.2.2.1.trans hgzp,
          by rw [hmeta2.1]; exact hgzsz, by rw [hmeta2.2.1]; exact hgzal⟩,
        ⟨plen, ⟨pblk, hpa2.trans hpb, hpk, hpp, hpsz, hpal⟩, strlenAt_congr_block hpa2 hplen,
          by rw [hG2 "path" _ (by gz_schema_field_tac) (by decide)]; exact hpath⟩, hmsgf,
        _, _, _, _, _, _, _, _, _, _, _, _, _,
        hmode2, rI "fd" _ (by gz_schema_field_tac) (by decide) _ f2, rN "size" _ (by gz_schema_field_tac) (by decide) _ hsize0,
        rN "want" _ (by gz_schema_field_tac) (by decide) _ f4, rI "direct" _ (by gz_schema_field_tac) (by decide) _ f5,
        rI "again" _ (by gz_schema_field_tac) (by decide) _ f6, rI "past" _ (by gz_schema_field_tac) (by decide) _ f7,
        rI "level" _ (by gz_schema_field_tac) (by decide) _ f8, rI "strategy" _ (by gz_schema_field_tac) (by decide) _ f9,
        rI "skip" _ (by gz_schema_field_tac) (by decide) _ f10, herr2,
        by unfold readNatField? at f12 ⊢; rw [hXh]; exact f12,
        by unfold readIntField? at f13 ⊢; rw [hXp]; exact f13,
        b1, ⟨fun hc => by simp [gw2] at hc, by rw [he']; decide, by rw [he']; decide⟩, b3, b4, Or.inl rfl, b6, b7, b8, b9, b10,
        fun h7 => absurd h7 (by decide), ?_, fun _ => ⟨hin0, hout0, hst0, hxh0, hag0, ?_, hdirr, hdirw⟩,
        fun ⟨h0, _⟩ => absurd h0 (by decide), fun ⟨h0, _⟩ => absurd h0 (by decide)⟩
      · intro hm; obtain ⟨rst, hrst⟩ := hmw hm; exact ⟨rst, rI "reset" _ (by gz_schema_field_tac) (by decide) _ hrst⟩
      · unfold readNatField? at hav0 ⊢; rw [hS2 "avail_in" _ (by gz_schema_field_tac)]; exact hav0
    have hfresh2 : HeapBlocksFreshFromLib m0 os0 gw2.ownedList := fun b hb => hfresh b (gzw_mem_clear_msg hb)
    have hlib2 : LibGlobalsOk prog gEnv m0 os0 m2 os := OSLocalEffect.to_libGlobalsOk hlib heff
      (fun b hm0 _ => ⟨fun ht => (by
          have hb := hL _ ht; subst hb
          have h1 := (hfresh _ hgz_own).1; rw [Option.isNone_iff_eq_none] at h1; rw [h1] at hm0; cases hm0),
        id, fun hF => (by
          have h1 := (hfresh _ (hF_own b hF)).1; rw [Option.isNone_iff_eq_none] at h1; rw [h1] at hm0; cases hm0),
        fun _ => rfl⟩) (fun _ => rfl)
    have hstr2 : OsStrerrorValid m0 m2 os (fun b => b ∈ gw2.ownedList) := fun b hb => by
      obtain ⟨h1, h2, h3, blk', hblk', hk, hpm⟩ := hstr b hb
      exact ⟨fun hm => h1 (gzw_mem_clear_msg hm), h2, h3, blk',
        (hpres2 b (by simp [hblk']) (fun e => h1 (e ▸ hgz_own)) h3 (fun e => h1 (hmsg_own b e))).trans hblk', hk, hpm⟩
    have hfp2 : FramePreserved m m2 (fun b =>
        b ∈ gw.ownedList ∨ b ∈ gw2.ownedList ∨ b = os.errnoBlk ∨ os.strerrorBlk = some b ∨ os.strerrorBlk = some b) :=
      OSLocalEffect.to_framePreserved heff
        (fun b _ hna => ⟨fun ht => hna (Or.inl ((hL _ ht) ▸ hgz_own)), id, fun hF => hna (Or.inl (hF_own b hF)),
          fun e => hna (Or.inr (Or.inr (Or.inl e))), fun _ => rfl⟩)
        (fun _ _ _ ha => ha.elim)
    have hspp2 : StackPostPreserved m m2 (fun _ => False) := heff.to_stackPostPreserved_lib hlib rfl
      (fun b blk' hb hk => ⟨fun ht => (by
        have := hL _ ht; subst this; rw [hgzb] at hb; cases hb; rw [hgzk] at hk; cases hk), id⟩)
    have Pstep : GzWriteStepPost prog gEnv m0 os0 m os gw m2 os gw2 :=
      ⟨hlib2, rfl, rfl, rfl, rfl, hinv2, hmode2, hfresh2, fun b hb hnb => absurd (gzw_mem_clear_msg hb) hnb,
        hstr2, fun b hb => Or.inl hb, hfp2, hspp2, OSLocalEffect.to_noHeapLeak heff (fun _ ha => ha.elim),
        gzStrmMsgSafe_of_write hmode2⟩
    refine gzw_initPostC_mk hPRE ⟨gw, BitVec.ofInt 32 (-1), gw2, rfl, rfl, Or.inr (by decide), Pstep, fun fld hf => ?_,
      by unfold readIntField?; rw [hXp], fun _ => ⟨e', herr2, by rw [he']; decide⟩, fun h0 => absurd h0 (by decide)⟩ ⟨Pstep, L, fun _ => False,
      (heff.mono (fun _ _ h => h) (fun _ h => h) (fun _ h => h) (fun _ h => h.elim)).congr_freed
        (fun b => ⟨fun hF => by
            rcases hF with h | ⟨h, _⟩; · exact h.elim
            · exact gw_msg_owned_not_clear hnd h,
          fun ⟨h1, h2⟩ => Or.inr ⟨gzw_msg_of_not_clear h1 h2, by
            obtain ⟨blk', hb', _⟩ := howned b h1; simp [hb']⟩⟩), ?_⟩
      (gzw_rest_of_size0 (rN "size" _ (by gz_schema_field_tac) (by decide) _ hsize0))
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl | rfl <;> exact hG2 _ _ (by gz_schema_field_tac) (by decide)
    · intro b hb
      rcases hb with ht | hf
      · exact Or.inl ((hL _ ht) ▸ hgz_own)
      · exact hf.elim

end Zlib.Proof

import Zlib.Proof.Gzwrite.ErrNodup
import Zlib.Proof.Gzwrite.DirExit2
import Zlib.Proof.Gzwrite.Init.Err
import Zlib.Proof.Gzwrite.Init.OutFail

/-! # The `gz_comp` error exit `gz_error(state, Z_ERRNO, zstrerror()); return -1;` (`Zlib.Proof.GzwriteCompErrExit`)

From a local step on `gz_state` (`again`, `strm` fields) after the entry, the `strerror` call and the
`gz_error` call establish `GzCompPostC` with return `-1`. -/

namespace Zlib.Proof
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzwrite Zlib.Proof.GzlibCore

theorem gzw_gzstate_field_errmsg {fld : String} {fd : FieldDesc} (hf : gzStateSchema.field? fld = some fd)
    (h1 : fld ≠ "err") (h2 : fld ≠ "msg") (hle : fd.off + fd.sz ≤ 136) : fd.off + fd.sz ≤ 120 := by
  obtain ⟨hmem, hnm⟩ := StructSchema.field?_mem hf
  simp only [gzStateSchema, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl <;>
    first | exact (by decide) | exact absurd hnm.symm h1 | exact absurd hnm.symm h2 | exact absurd hle (by decide)

theorem gzw_comp_errExit {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0)
    {mE : Mem} {osE : OSState} {gwP : GzWitness} {flush : BitVec 32} {sz : Nat}
    (hpreC : GzCompPre prog gEnv m0 os0 mE osE [.ptr gwP.gzBid 0, .int .i32 flush])
    (hP : GzWriteStepPreCore false prog gEnv m0 os0 mE osE gwP)
    (hsz : readNatField? prog.tags mE (.ptr gwP.gzBid 0) "gz_state" "size" = some sz) (hpos : 0 < sz)
    {m4 : Mem} {mr : List (BlockId × Nat × Nat)}
    (E4 : OSLocalEffect mE m4 osE osE mr (fun _ => False) (fun _ => False) (fun _ => False))
    (hmr : ∀ r ∈ mr, r.1 = gwP.gzBid ∧ ((76 ≤ r.2.1 ∧ r.2.2 ≤ 80) ∨ 136 ≤ r.2.1))
    (hinv4 : GzStateInvBase true true false prog.tags gEnv m4 gwP)
    (hcl4 : ∀ nI aI, readField? prog.tags mE (.ptr gwP.gzBid 136) "z_stream_s" "next_in" = some nI →
      readNatField? prog.tags mE (.ptr gwP.gzBid 136) "z_stream_s" "avail_in" = some aI →
      ∃ nI' aI', readField? prog.tags m4 (.ptr gwP.gzBid 136) "z_stream_s" "next_in" = some nI' ∧
        readNatField? prog.tags m4 (.ptr gwP.gzBid 136) "z_stream_s" "avail_in" = some aI' ∧ aI' ≤ aI ∧
        (aI' = aI → nI' = nI) ∧
        (aI' < aI → ∃ ib ioff, nI = .ptr ib ioff ∧ nI' = .ptr ib (Int64.ofInt (ioff.toInt + (aI - aI'))) ∧
          (aI' = 0 ∨ Readable m4 nI' aI')))
    {e : BitVec 32} {sb : BlockId} {m' : Mem} {os' : OSState}
    (hsp : StrerrorPost m4 osE [.int .i32 e] (.ptr sb 0) m' os') :
    GzErrorCorePre prog gEnv m0 os0 m' os' [.ptr gwP.gzBid 0, .int .i32 (BitVec.ofInt 32 (-1)), .ptr sb 0] ∧
    ∀ rv2 m'' os'', GzErrorCorePost prog gEnv m0 os0 m' os'
        [.ptr gwP.gzBid 0, .int .i32 (BitVec.ofInt 32 (-1)), .ptr sb 0] rv2 m'' os'' →
      GzCompPostC prog gEnv m0 os0 mE osE [.ptr gwP.gzBid 0, .int .i32 flush] (.int .i32 (BitVec.ofInt 32 (-1)))
        m'' os'' := by
  have hP0 := hP
  obtain ⟨hlib, inv, hmode, hfresh, hsv, _⟩ := hP0
  have hgz_own : gwP.gzBid ∈ gwP.ownedList := by simp [GzWitness.ownedList]
  have hne_err : gwP.gzBid ≠ osE.errnoBlk := by rw [hlib.2.2.errnoBlkEq]; exact (hfresh _ hgz_own).2
  obtain ⟨gzb, hgzb, hgzk, _⟩ := inv.2.1
  have G4 : ∀ fld fd, gzStateSchema.field? fld = some fd → fld ≠ "again" → fd.off + fd.sz ≤ 136 →
      readField? prog.tags m4 (.ptr gwP.gzBid 0) "gz_state" fld = readField? prog.tags mE (.ptr gwP.gzBid 0) "gz_state" fld :=
    fun fld fd hf hna hle => readField?_gz_of_osLocalEffect h E4 hgzb hne_err id (fun _ => rfl) hf (fun r hr _ => by
      have ha := gzw_gzstate_field_again hf hna
      obtain ⟨_, h1 | h1⟩ := hmr r hr <;> omega)
  have hmode4 : readIntField? prog.tags m4 (.ptr gwP.gzBid 0) "gz_state" "mode" = some 31153 := by
    unfold readIntField? at hmode ⊢; rw [G4 "mode" _ (by gz_schema_field_tac) (by decide) (by decide)]; exact hmode
  have F4 := gzw_frozenStep_local hP E4 (fun b ⟨r, hr, hrb⟩ => by rw [← hrb, (hmr r hr).1]; exact hgz_own)
    hinv4 hmode4 (gzStrmMsgSafe_of_write hmode4)
  have hP4 := gzw_pre_of_post F4.1
  have hsv4 := hP4.2.2.2.2.1
  have hlib4 := hP4.1
  obtain ⟨gzb4, hgzb4, hgzk4, hgzp4, hgzsz4, hgzal4⟩ := hinv4.2.1
  have pre' := gzw_errPre_after_strerror (gzw_errPre_null (BitVec.ofInt 32 (-1)) hP4)
    (fun b hb => let ⟨_, h2, h3, sblk, hs, hk, _⟩ := hsv4 b hb; ⟨h2, h3, sblk, hs, hk⟩) hsp
  refine ⟨pre', fun rv2 m'' os'' hpo2 => ?_⟩
  obtain ⟨_, hos2, st, ev, ma, gzB, pB, mb?, mb'?, hargs2, hst2, _, heffE, _, hmnone, hmsome, hnew, herr'⟩ := hpo2
  subst hos2
  cases hargs2
  injection hst2 with hgB _
  subst hgB
  obtain ⟨e', herr2, hsome', hnone', _, hmsgf⟩ := herr'
  have Es := gzw_osLE_of_strerrorPost hsp
  have hstrG : ∀ b, osE.strerrorBlk = some b → ∃ sblk, m4.blocks b = some sblk ∧ sblk.kind = .global :=
    fun b hb => let ⟨_, _, _, sblk, hs, hk, _⟩ := hsv4 b hb; ⟨sblk, hs, hk⟩
  have hkeep : ∀ {b : BlockId} {blk : Block}, m4.blocks b = some blk → blk.kind = .heap → m'.blocks b = m4.blocks b :=
    fun hb hk => gzw_strerrorPost_heap_keep hstrG hsp hb hk
  have hgz' : m'.blocks gwP.gzBid = m4.blocks gwP.gzBid := hkeep hgzb4 hgzk4
  -- the old message block is the witness's
  have inv40 := hinv4
  obtain ⟨hnd4, _, ⟨plen, ⟨pblk, hpb, hpk, hpp, _, _⟩, hplen, hpath⟩, hmsg4, mode, fd, size, want, direct, again, past,
    level, strat, skip, err, xHave, xPos, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, b1, b2, _⟩ := inv40
  have hmbq : mb? = gwP.msg? := by
    have hmsgm : readField? prog.tags m' (.ptr gwP.gzBid 0) "gz_state" "msg" =
        readField? prog.tags m4 (.ptr gwP.gzBid 0) "gz_state" "msg" := readField?_congr_block prog.tags hgz'
    have herrm : readIntField? prog.tags m' (.ptr gwP.gzBid 0) "gz_state" "err" = some err := by
      rw [readIntField?_congr_block prog.tags hgz']; exact f11
    cases hmg : gwP.msg? with
    | none =>
      rw [hmg] at hmsg4
      cases hc : mb? with
      | none => rfl
      | some x => have := (hmsome x hc).1; rw [hmsgm, hmsg4] at this; cases this
    | some mb =>
      rw [hmg] at hmsg4
      obtain ⟨_, _, _, hmf⟩ := hmsg4
      cases hc : mb? with
      | none =>
        rcases hmnone hc with h0 | h0
        · rw [hmsgm, hmf] at h0; cases h0
        · rw [herrm] at h0; cases h0; exact absurd rfl (b2.1 (by simp [hmg]))
      | some x => have := (hmsome x hc).1; rw [hmsgm, hmf] at this; cases this; rfl
  subst hmbq
  have hnd := inv.1
  have hmsg_ne : ∀ mb, gwP.msg? = some mb → mb ≠ gwP.gzBid ∧ mb ≠ gwP.pathBid := fun mb hmg => by
    have hnd' := hnd
    dsimp only [GzWitness.ownedList] at hnd'; rw [hmg] at hnd'; simp only [Option.toList_some, List.cons_append] at hnd'
    rcases List.nodup_cons.mp hnd' with ⟨h1, hnd1⟩; rcases List.nodup_cons.mp hnd1 with ⟨h2, _⟩
    exact ⟨fun heq => h1 (by simp [heq]), fun heq => h2 (by simp [heq])⟩
  have E5 := osLE_drop_mb (Es.trans heffE) (fun b hb => by rcases hb with h | h | ⟨_, h⟩ <;> exact h.elim)
  have hT5 : ∀ x, TouchesBlock ([] ++ [(gwP.gzBid, 120, 136)]) x → x = gwP.gzBid := fun x ⟨r, hr, hrx⟩ => by
    simp only [List.nil_append, List.mem_singleton] at hr; subst hr; exact hrx.symm
  have hnf5 : ∀ b, gwP.msg? ≠ some b → ¬ (False ∨ (gwP.msg? = some b ∧ (m4.blocks b).isSome = true)) :=
    fun b hm hf => by rcases hf with h | ⟨h, _⟩; exact h; exact hm h
  have hnfgz := hnf5 _ (fun h => (hmsg_ne _ h).1 rfl)
  have hse : ∀ b, b ∈ gwP.ownedList → osE.strerrorBlk = some b → os''.strerrorBlk = osE.strerrorBlk :=
    fun b hb hs => absurd hb (hsv4 b hs).1
  have hne_err4 : gwP.gzBid ≠ osE.errnoBlk := hne_err
  have G5 : ∀ fld fd, gzStateSchema.field? fld = some fd → fd.off + fd.sz ≤ 120 →
      readField? prog.tags m'' (.ptr gwP.gzBid 0) "gz_state" fld = readField? prog.tags m4 (.ptr gwP.gzBid 0) "gz_state" fld :=
    fun fld fd hf hle => readField?_gz_of_osLocalEffect h E5 hgzb4 hne_err4 hnfgz (hse _ hgz_own) hf (fun r hr _ => by
      simp only [List.nil_append, List.mem_singleton] at hr; subst hr; exact Or.inr (by dsimp only; omega))
  have Z5 : ∀ fld fd, zStreamSchema.field? fld = some fd →
      readField? prog.tags m'' (.ptr gwP.gzBid 136) "z_stream_s" fld = readField? prog.tags m4 (.ptr gwP.gzBid 136) "z_stream_s" fld :=
    fun fld fd hf => readField?_strm_of_osLocalEffect h E5 hgzb4 hne_err4 hnfgz (hse _ hgz_own) hf (fun r hr _ => by
      simp only [List.nil_append, List.mem_singleton] at hr; subst hr; dsimp only; omega)
  have hpres5 : ∀ b, (m4.blocks b).isSome = true → b ≠ gwP.gzBid → b ≠ osE.errnoBlk → gwP.msg? ≠ some b →
      osE.strerrorBlk ≠ some b → m''.blocks b = m4.blocks b := fun b hs hg he hm hns =>
    E5.2.2.2.2.1 b hs (fun ht => hg (hT5 _ ht)) id (hnf5 b hm) he (fun h => absurd h hns)
  have hsz4 : readNatField? prog.tags m4 (.ptr gwP.gzBid 0) "gz_state" "size" = some sz := by
    unfold readNatField? at hsz ⊢; rw [G4 "size" _ (by gz_schema_field_tac) (by decide) (by decide)]; exact hsz
  obtain ⟨inb, hinw, hin4⟩ := gzw_in_exists hinv4 hmode4 hsz4 hpos
  have h8 : sizeofTy prog.tags (.typedef "z_off64_t" (.int .i64)) = 8 := by
    rw [← sizeofTy_unqual]; show sizeofTy prog.tags (.int .i64) = 8; rw [sizeofTy_int]; rfl
  have e0 : (Int64.ofInt ((0 : Int64).toInt + ((0 : Nat) : Int))).toInt.toNat = 0 := by decide
  have e8 : (Int64.ofInt ((0 : Int64).toInt + ((8 : Nat) : Int))).toInt.toNat = 8 := by decide
  have e16 : (Int64.ofInt ((0 : Int64).toInt + ((16 : Nat) : Int))).toInt.toNat = 16 := by decide
  have hr120 : ∀ r ∈ ([] ++ [(gwP.gzBid, 120, 136)] : List (BlockId × Nat × Nat)), r.1 = gwP.gzBid → 120 ≤ r.2.1 :=
    fun r hr _ => by simp only [List.nil_append, List.mem_singleton] at hr; subst hr; exact Nat.le_refl _
  have X5 : ∀ fld, (fld = "have" ∨ fld = "next" ∨ fld = "pos") →
      readField? prog.tags m'' (.ptr gwP.gzBid 0) "gzFile_s" fld = readField? prog.tags m4 (.ptr gwP.gzBid 0) "gzFile_s" fld := by
    rintro fld (rfl | rfl | rfl)
    · exact readField?_eq_of_osLocalEffect_ranges E5 hgzb4 hne_err4 hnfgz (hse _ hgz_own)
        (by rw [h.base.prog_tags_eq]; exact fieldLayout_gzFile_s_have) (by decide)
        (fun r hr hrb => Or.inr (by rw [e0, sizeofTy_int]; exact Nat.le_trans (by decide) (hr120 r hr hrb)))
    · exact readField?_eq_of_osLocalEffect_ranges E5 hgzb4 hne_err4 hnfgz (hse _ hgz_own)
        (by rw [h.base.prog_tags_eq]; exact fieldLayout_gzFile_s_next) (by decide)
        (fun r hr hrb => Or.inr (by rw [e8, sizeofTy_ptr]; exact Nat.le_trans (by decide) (hr120 r hr hrb)))
    · exact readField?_eq_of_osLocalEffect_ranges E5 hgzb4 hne_err4 hnfgz (hse _ hgz_own)
        (by rw [h.base.prog_tags_eq]; exact fieldLayout_gzFile_s_pos) (by decide)
        (fun r hr hrb => Or.inr (by rw [e16, h8]; exact Nat.le_trans (by decide) (hr120 r hr hrb)))
  obtain ⟨gzb5, hgzb5, hme5, _⟩ := E5.2.2.2.2.2.1 gwP.gzBid gzb4 hgzb4 hne_err4
    (Or.inl ⟨(gwP.gzBid, 120, 136), by simp, rfl⟩) hnfgz (hse _ hgz_own)
  have howned4 := hinv4.owned_heap
  have hne_err_of : ∀ b, b ∈ gwP.ownedList → b ≠ osE.errnoBlk := fun b hb e =>
    (hfresh b hb).2 (e.trans hlib.2.2.errnoBlkEq)
  have hpresO : ∀ b, b ∈ gwP.ownedList → b ≠ gwP.gzBid → gwP.msg? ≠ some b → m''.blocks b = m4.blocks b :=
    fun b hb hg hm => by
      obtain ⟨blk, hblk, _⟩ := howned4 b hb
      exact hpres5 b (by rw [hblk]; rfl) hg (hne_err_of b hb) hm (fun hs => (hsv4 b hs).1 hb)
  have hinb_own : inb ∈ gwP.ownedList := by simp [GzWitness.ownedList, hinw]
  have hinb_ng : inb ≠ gwP.gzBid := fun e => gzw_ne_in hnd hinw (b := gwP.gzBid) (by simp [GzWitness.ownedList]) e.symm
  have hinb_nm : gwP.msg? ≠ some inb := fun hm => gzw_ne_in hnd hinw (b := inb) (by simp [GzWitness.ownedList, hm]) rfl
  have hinb_eq := hpresO inb hinb_own hinb_ng hinb_nm
  have hnoneM : ∀ mb, mb'? = some mb → mb ∉ ({ gwP with msg? := none } : GzWitness).ownedList := fun mb hm hmem => by
    have hnew' := hnew; rw [hm] at hnew'
    obtain ⟨hn', _⟩ := hnew'
    have hown := gzw_mem_clear_msg hmem
    obtain ⟨blk, hblk, hk, _⟩ := howned4 mb hown
    rw [hkeep hblk hk, hblk] at hn'; cases hn'
  have hinv2 : GzStateInvBase true true false prog.tags gEnv m'' { gwP with msg? := mb'? } :=
    gzwInv_transfer_msg (cI' := false) hinv4 hmode4 hsz4 hpos hin4
      (fun fld fd hf _ hle _ he hm => G5 fld fd hf (gzw_gzstate_field_errmsg hf he hm hle))
      (fun fld hf => X5 fld (hf.elim Or.inl (fun h => Or.inr (Or.inl h))))
      (fun s p hs hp => ⟨s, p, by unfold readIntField? at hs ⊢; rw [G5 "skip" _ (by gz_schema_field_tac) (by decide)]; exact hs,
        by unfold readIntField? at hp ⊢; rw [X5 "pos" (Or.inr (Or.inr rfl))]; exact hp, rfl, gzw_skip_nonneg hinv4 s hs,
        Int.le_refl _⟩)
      (fun fld fd hf _ => Z5 fld fd hf)
      ⟨gzb5, hgzb5, hme5.2.2.2.1.trans hgzk4, hme5.2.2.1.trans hgzp4, by rw [hme5.1]; exact hgzsz4,
        by rw [hme5.2.1]; exact hgzal4⟩
      (fun b hb hg _ hm => hpresO b hb hg hm)
      (fun blk1 hb1 => ⟨blk1, by rw [hinb_eq]; exact hb1, BlockMetaEq.refl _, fun hc => by cases hc⟩)
      (gzw_nodup_set_msg (gw_nodup_clear_msg hnd) hnoneM) herr2
      (fun hs => (hsome' hs).2)
      (by
        have hm1 : (BitVec.ofInt 32 (-1)).toInt = -1 := by decide
        cases hc : mb'? with
        | none => rcases hnone' hc with h1 | h1 <;> omega
        | some _ => have := (hsome' (by rw [hc]; rfl)).1; omega)
      (fun hm => by rw [hm] at hmsgf; exact hmsgf) (fun mb hm => by
        have hnew' := hnew; rw [hm] at hnew'
        obtain ⟨_, _, _, _, _, _, mblk', hb', hk', hp', mlen', hsl'⟩ := hnew'
        rw [hm] at hmsgf
        obtain ⟨blk, hb, _, hlt, _⟩ := strlenAt_spec hsl'
        rw [hb'] at hb; cases hb
        exact ⟨mlen', ⟨mblk', hb', hk', hp', by simp at hlt; omega, mblk'.alignPos⟩, hsl', hmsgf⟩)
  -- the strerror call, unfolded
  have hsp0 := hsp
  obtain ⟨hleS, bidS, blkS, _, hrvS, hosS, hgeS, _, hnoneS, hsomeS, _, _, hpermS, hkindS, _, _, _, holdS, hotherS⟩ := hsp0
  injection hrvS with hbS _
  subst hbS
  have hmode2 : readIntField? prog.tags m'' (.ptr gwP.gzBid 0) "gz_state" "mode" = some 31153 := by
    unfold readIntField? at hmode4 ⊢; rw [G5 "mode" _ (by gz_schema_field_tac) (by decide)]; exact hmode4
  -- the whole effect
  have Etot := osLE_drop_mb (E4.trans E5) (fun b hb => by rcases hb with h | h | ⟨_, h⟩ <;> exact h.elim)
  have hTt : ∀ x, TouchesBlock (mr ++ ([] ++ [(gwP.gzBid, 120, 136)])) x → x = gwP.gzBid := fun x ⟨r, hr, hrx⟩ => by
    rcases List.mem_append.mp hr with hr | hr
    · rw [← hrx, (hmr r hr).1]
    · exact hT5 x ⟨r, hr, hrx⟩
  have hmb'ne : ∀ mb, mb'? = some mb → gwP.msg? ≠ some mb := fun mb hm hmo => by
    have hnew' := hnew; rw [hm] at hnew'
    obtain ⟨_, _, _, _, _, hne', _⟩ := hnew'
    exact hne' mb hmo rfl
  have hown_mE : ∀ b, b ∈ gwP.ownedList → (mE.blocks b).isSome = true := fun b hb => by
    obtain ⟨blk, hblk, _⟩ := inv.owned_heap b hb; rw [hblk]; rfl
  have hown_m4 : ∀ b, b ∈ gwP.ownedList → (m4.blocks b).isSome = true := fun b hb => by
    obtain ⟨blk, hblk, _⟩ := howned4 b hb; rw [hblk]; rfl
  have Ec := gzw_osEff_congr (a2 := fun b => b ∈ ({ gwP with msg? := mb'? } : GzWitness).ownedList ∧ b ∉ gwP.ownedList)
    (f2 := fun b => b ∈ gwP.ownedList ∧ b ∉ ({ gwP with msg? := mb'? } : GzWitness).ownedList)
    (fun b => ⟨fun ha => ?_, fun ha => ?_⟩) (fun b => ⟨fun hf => ?_, fun hf => ?_⟩) Etot
  rotate_left
  · rcases ha with ⟨h, _⟩ | ⟨h, _⟩ | h
    · exact h.elim
    · exact h.elim
    · refine ⟨gzw_mem_set_msg.mpr (Or.inr h), fun hb0 => ?_⟩
      by_cases hc : b ∈ ({ gwP with msg? := none } : GzWitness).ownedList
      · exact hnoneM b h hc
      · exact hmb'ne b h (gzw_msg_of_not_clear hb0 hc)
  · obtain ⟨h2, h0⟩ := ha
    rcases gzw_mem_set_msg.mp h2 with h | h
    · exact absurd (gzw_mem_clear_msg h) h0
    · exact Or.inr (Or.inr h)
  · rcases hf with h | ⟨h | ⟨h, _⟩, _⟩
    · exact h.elim
    · exact h.elim
    · refine ⟨(gw_msg_owned_not_clear hnd h).1, fun hb2 => ?_⟩
      rcases gzw_mem_set_msg.mp hb2 with h' | h'
      · exact (gw_msg_owned_not_clear hnd h).2 h'
      · exact hmb'ne b h' h
  · obtain ⟨h0, h2⟩ := hf
    have hc : b ∉ ({ gwP with msg? := none } : GzWitness).ownedList := fun hc => h2 (gzw_mem_set_msg.mpr (Or.inl hc))
    exact Or.inr ⟨Or.inr ⟨gzw_msg_of_not_clear h0 hc, hown_m4 b h0⟩, hown_mE b h0⟩
  have hlibS := gzw_lib_of_strerrorPost hlib4 (fun b hb => let ⟨_, h2, h3, _⟩ := hsv4 b hb; ⟨h2, h3⟩) hsp
  have hlib2 : LibGlobalsOk prog gEnv m0 os0 m'' os'' := OSLocalEffect.to_libGlobalsOk hlib Etot
    (fun b hm0 _ => ⟨fun ht => (by
        have hb := hTt _ ht; subst hb
        have h1 := (hfresh _ hgz_own).1; rw [Option.isNone_iff_eq_none] at h1; rw [h1] at hm0; cases hm0),
      id, fun hF => (by
        rcases hF with h | ⟨h | ⟨h, _⟩, _⟩
        · exact h
        · exact h
        · have h1 := (hfresh _ (gw_msg_owned_not_clear hnd h).1).1
          rw [Option.isNone_iff_eq_none] at h1; rw [h1] at hm0; cases hm0),
      fun hs => absurd hm0 (by
        have := (hsv b hs).2.1; rw [Option.isNone_iff_eq_none] at this; rw [this]; decide)⟩)
    (fun hs => absurd (hsv _ hs).2.2.1 (fun h => h rfl))
  have hfresh2 : HeapBlocksFreshFromLib m0 os0 ({ gwP with msg? := mb'? } : GzWitness).ownedList := fun b hb => by
    rcases gzw_mem_set_msg.mp hb with h' | h'
    · exact hfresh b (gzw_mem_clear_msg h')
    · have hnew' := hnew; rw [h'] at hnew'
      obtain ⟨_, h1, h2, _⟩ := hnew'
      exact ⟨h1, h2⟩
  have hnb_m' : mE.nextBlock ≤ m'.nextBlock := Nat.le_trans E4.1 hleS
  have hnew2 : ∀ b ∈ ({ gwP with msg? := mb'? } : GzWitness).ownedList, b ∉ gwP.ownedList → (mE.blocks b).isNone = true :=
    fun b hb hb0 => by
      rcases gzw_mem_set_msg.mp hb with h' | h'
      · exact absurd (gzw_mem_clear_msg h') hb0
      · have hnew' := hnew; rw [h'] at hnew'
        obtain ⟨hn', _, _, _, _, _, mblk', hb', _⟩ := hnew'
        have := (heffE.2.2.2.2.2.2.2.2.2 b mblk' (Option.isNone_iff_eq_none.mp hn') hb').1
        rw [mE.fresh b (Nat.le_trans hnb_m' this)]; rfl
  have hsbm'' : m''.blocks sb = some blkS := by
    have hs' : (m'.blocks sb).isSome = true := by rw [hsomeS]; rfl
    have hng : sb ≠ gwP.gzBid := fun e => by rw [e, hgzb4] at hnoneS; cases hnoneS
    have hne : sb ≠ os''.errnoBlk := fun e => by
      have he2 : os''.errnoBlk = osE.errnoBlk := by rw [hosS]
      obtain ⟨eb, heb, _⟩ := hlib4.2.2.errnoValid
      rw [e, he2, heb] at hnoneS; cases hnoneS
    have hnfr : ¬ (gwP.msg? = some sb) := fun hm => by
      have := hown_m4 _ (gw_msg_owned_not_clear hnd hm).1; rw [hnoneS] at this; cases this
    rw [← hsomeS]
    exact heffE.2.2.2.2.1 sb hs' (fun ⟨r, hr, hrb⟩ => by simp at hr; subst hr; exact hng hrb.symm) id hnfr hne
      (fun _ => rfl)
  have hsv2 : OsStrerrorValid m0 m'' os'' (fun b => b ∈ ({ gwP with msg? := mb'? } : GzWitness).ownedList) := by
    have hv := gzw_strValid_of_strerrorPost (disj := fun b => b ∈ gwP.ownedList) hlib4 hown_m4 hsp
    intro b hb
    obtain ⟨h1, h2, h3, blk, _, hk, hp⟩ := hv b hb
    rw [hosS] at hb; cases hb
    refine ⟨fun hm => ?_, h2, h3, blkS, hsbm'', hkindS, hpermS⟩
    rcases gzw_mem_set_msg.mp hm with h' | h'
    · exact h1 (gzw_mem_clear_msg h')
    · have hnew' := hnew; rw [h'] at hnew'
      obtain ⟨hn', _⟩ := hnew'; rw [hsomeS] at hn'; cases hn'
  have hstr2 : ∀ b, os''.strerrorBlk = some b → osE.strerrorBlk = some b ∨ (mE.blocks b).isNone = true := by
    intro b hb; rw [hosS] at hb; cases hb
    exact Or.inr (by rw [mE.fresh _ (Nat.le_trans E4.1 hgeS)]; rfl)
  have hFR : FramePreserved mE m'' (fun b => b ∈ gwP.ownedList ∨ b ∈ ({ gwP with msg? := mb'? } : GzWitness).ownedList ∨
      b = osE.errnoBlk ∨ osE.strerrorBlk = some b ∨ os''.strerrorBlk = some b) :=
    OSLocalEffect.to_framePreserved Ec
      (fun b _ hna => ⟨fun ht => hna (Or.inl ((hTt _ ht) ▸ hgz_own)), id, fun hf => hna (Or.inl hf.1),
        fun e => hna (Or.inr (Or.inr (Or.inl e))), fun hs => absurd (Or.inr (Or.inr (Or.inr (Or.inl hs)))) hna⟩)
      (fun b _ hna ha => hna (Or.inr (Or.inl ha.1)))
  have hSPs : StackPostPreserved m4 m' (fun _ => False) := ⟨hleS, fun b blk hb hk => ⟨fun _ => by
      rw [hotherS b (fun e => by rw [e, hnoneS] at hb; cases hb) (fun old ho e => by
        subst e; obtain ⟨sblk, hs, hk'⟩ := hstrG b ho; rw [hs] at hb; cases hb; rw [hk'] at hk; cases hk)]; exact hb,
      blk, by
        rw [hotherS b (fun e => by rw [e, hnoneS] at hb; cases hb) (fun old ho e => by
          subst e; obtain ⟨sblk, hs, hk'⟩ := hstrG b ho; rw [hs] at hb; cases hb; rw [hk'] at hk; cases hk)]; exact hb,
      hk⟩⟩
  have hSPe : StackPostPreserved m' m'' (fun _ => False) := heffE.to_stackPostPreserved_lib hlibS rfl
    (fun b blk hb hk => ⟨fun ⟨r, hr, hrb⟩ => (by
      simp only [List.mem_singleton] at hr; subst hr
      rw [← hrb, hgz', hgzb4] at hb; cases hb; rw [hgzk4] at hk; cases hk), id⟩)
  have hSP0 := (F4.1.2.2.2.2.2.2.2.2.2.2.2.2.1.trans hSPs).trans hSPe
  have hSP : StackPostPreserved mE m'' (fun _ => False) :=
    ⟨hSP0.1, fun b blk hb hk => let ⟨a, c⟩ := hSP0.2 b blk hb hk; ⟨fun _ => a (fun h => by
      rcases h with (h | h) | h <;> exact h), c⟩⟩
  have Pstep : GzWriteStepPostCore false prog gEnv m0 os0 mE osE gwP m'' os'' { gwP with msg? := mb'? } :=
    ⟨hlib2, by rw [hosS], by rw [hosS], rfl, rfl, hinv2, hmode2, hfresh2, hnew2, hsv2, hstr2, hFR, hSP,
      OSLocalEffect.to_noHeapLeak Ec (fun b ha => ha.1), gzStrmMsgSafe_of_write hmode2⟩
  have Fz : FrozenGzWriteStepPostCore false prog gEnv m0 os0 mE osE gwP m'' os'' { gwP with msg? := mb'? } :=
    ⟨Pstep, _, fun _ => False, Ec, fun b hb => by
      rcases hb with ht | h
      · exact Or.inl ((hTt _ ht) ▸ hgz_own)
      · exact h.elim⟩
  -- the frozen `gz_comp` post
  obtain ⟨gwQ, flQ, hargsQ, hpQ, _, _, hcaseQ⟩ := hpreC
  have hgQ : gwQ.gzBid = gwP.gzBid := by
    simp only [List.cons.injEq, Val.ptr.injEq, and_true] at hargsQ; exact hargsQ.1.symm
  have hQP : gwQ = gwP := gzw_gw_unique hpQ.2.1 inv hgQ hpQ.2.2.1
  rw [hQP] at hcaseQ
  have hE4pres : ∀ b, (mE.blocks b).isSome = true → b ≠ gwP.gzBid → b ≠ osE.errnoBlk →
      osE.strerrorBlk ≠ some b → m4.blocks b = mE.blocks b := fun b hs hg he hns =>
    E4.2.2.2.2.1 b hs (fun ⟨r, hr, hrb⟩ => hg (by rw [← hrb, (hmr r hr).1])) id id he (fun h => absurd h hns)
  have hinbE : m''.blocks inb = mE.blocks inb := hinb_eq.trans (hE4pres inb (hown_mE inb hinb_own) hinb_ng
    (hne_err_of inb hinb_own) (fun hs => (hsv inb hs).1 hinb_own))
  have hd24 : ∀ r ∈ mr, r.1 = gwP.gzBid → 24 ≤ r.2.1 := fun r hr _ => by
    obtain ⟨_, h1 | h1⟩ := hmr r hr <;> omega
  have hposE := (gzw_readField_x_of_eff h E4 hgzb hne_err).2 hd24
  refine ⟨⟨⟨⟨gwP, flush, BitVec.ofInt 32 (-1), _, rfl, rfl, Or.inr (by decide), ?_, fun fld hf => ?_, fun _ => ?_,
    fun h0 => ?_, fun sz' nI aI hs _ hni hav => ?_, Pstep⟩, gwP, flush, _, rfl, Fz⟩, fun gz' sz' hh hs hp => ?_⟩,
    gzw_compCoh_of_own (gw' := { gwP with msg? := mb'? }) rfl hP rfl rfl (fun ib hi => by rw [hinw] at hi; cases hi; exact hinbE) Fz⟩
  · unfold readIntField?; rw [X5 "pos" (Or.inr (Or.inr rfl)), hposE]
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl <;>
      exact (G5 _ _ (by gz_schema_field_tac) (by decide)).trans (G4 _ _ (by gz_schema_field_tac) (by decide) (by decide))
  · refine ⟨e', herr2, ?_⟩
    have hm1 : (BitVec.ofInt 32 (-1)).toInt = -1 := by decide
    cases hc : mb'? with
    | none => rcases hnone' hc with h1 | h1 <;> omega
    | some _ => have := (hsome' (by rw [hc]; rfl)).1; omega
  · rw [hsz] at h0; cases h0; omega
  · rw [hsz] at hs; cases hs
    obtain ⟨nI', aI', hni4, hav4, hle, heq, hlt⟩ := hcl4 nI aI hni hav
    refine ⟨rfl, by unfold readNatField? at hsz4 ⊢; rw [G5 "size" _ (by gz_schema_field_tac) (by decide)]; exact hsz4,
      fun ib hi => by rw [hinw] at hi; cases hi; exact hinbE, nI', aI', by rw [Z5 "next_in" _ (by gz_schema_field_tac)]; exact hni4,
      by unfold readNatField? at hav4 ⊢; rw [Z5 "avail_in" _ (by gz_schema_field_tac)]; exact hav4, hle, heq,
      fun hl => ?_, fun _ hr0 => absurd hr0 (by decide)⟩
    obtain ⟨ib, ioff, hnI, hnI', hrd⟩ := hlt hl
    refine ⟨ib, ioff, hnI, hnI', hrd.imp id (fun hR => ?_)⟩
    obtain ⟨b, off, blk, hp, hb, hbnd, hby⟩ := hR
    have hp0 := hp
    rw [hnI'] at hp; injection hp with hb' _; subst hb'
    rcases hcaseQ with h00 | ⟨sz0, nI0, aI0, _, _, hni0, _, _, hdisj0⟩
    · rw [hsz] at h00; cases h00; omega
    rw [hni] at hni0; cases hni0
    have hpb : PtrBlock nI = some ib := by rw [hnI]; rfl
    have hpr := hpres5 ib (by rw [hb]; rfl) (fun e => hdisj0 ib hpb (Or.inl e)) (fun e => hdisj0 ib hpb (Or.inr (Or.inr (Or.inr (Or.inl e)))))
      (fun e => hdisj0 ib hpb (Or.inr (Or.inr (Or.inl e)))) (fun e => hdisj0 ib hpb (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl e))))))
    exact ⟨ib, off, blk, hp0, by rw [hpr]; exact hb, hbnd, hby⟩
  · simp only [List.head?_cons, Option.some.injEq, Val.ptr.injEq, and_true] at hh
    subst hh
    exact (G5 "in" _ (by gz_schema_field_tac) (by decide)).trans (G4 "in" _ (by gz_schema_field_tac) (by decide) (by decide))

end Zlib.Proof

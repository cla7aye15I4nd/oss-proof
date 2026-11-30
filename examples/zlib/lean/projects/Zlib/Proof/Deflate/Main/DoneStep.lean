import Zlib.Proof.Deflate.Main.DoneInv

/-!
# `deflate()` — `block_done` composition up to `flush_pending` (`Zlib.Proof.DeflateMainDoneStep`)

`DMLocalH`: `DMLocal` whose effect may also cover the `head` block (`CLEAR_HASH`). `dm_step_hfl`: the
`dmt_step_lfl` composition with a `DMLocalH` first leg.
-/

namespace Zlib.Proof.DeflateMain

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate Zlib.Proof Zlib.Proof.DeflateMainTrl Zlib.Proof.DeflateApi

set_option maxRecDepth 200000

/-- A local change of the state block, `pending_buf` and `head`. -/
def DMLocalH (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (mA mB : Mem) (os : OSState) (sb : BlockId)
    (soff : Int64) (dw : DeflateWitness) : Prop :=
  LibGlobalsOk prog gEnv m0 os0 mB os ∧ DeflateStateInv prog.tags gEnv mB (.ptr sb soff) dw ∧
  DeflateRestSlack prog.tags mB dw ∧
  readField? prog.tags mB (.ptr dw.stBid 0) "internal_state" "gzhead" =
    readField? prog.tags mA (.ptr dw.stBid 0) "internal_state" "gzhead" ∧
  (∀ w, readIntField? prog.tags mA (.ptr dw.stBid 0) "internal_state" "wrap" = some w → w ≠ 0 →
    ∃ w', readIntField? prog.tags mB (.ptr dw.stBid 0) "internal_state" "wrap" = some w' ∧ w' ≠ 0) ∧
  LocalEffect mA mB os os [] (fun b => b = dw.stBid ∨ b = dw.pbufBid ∨ b = dw.headBid) (fun _ => False)
    (fun _ => False) ∧
  StackPostPreserved mA mB (fun _ => False)

theorem DMLocal.toH {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {mA mB : Mem} {os : OSState}
    {sb : BlockId} {soff : Int64} {dw : DeflateWitness} (hl : DMLocal prog gEnv m0 os0 mA mB os sb soff dw) :
    DMLocalH prog gEnv m0 os0 mA mB os sb soff dw :=
  ⟨hl.1, hl.2.1, hl.2.2.1, hl.2.2.2.1, hl.2.2.2.2.1,
    LocalEffect.mono (fun _ _ h => h) (fun _ h => h) (fun _ h => Or.imp_right Or.inl h) (fun _ h => h)
      hl.2.2.2.2.2.1, hl.2.2.2.2.2.2⟩

theorem dmLocalH_errno {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {mA mB : Mem} {os : OSState}
    {sb : BlockId} {soff : Int64} {dw : DeflateWitness}
    (hl : DMLocalH prog gEnv m0 os0 mA mB os sb soff dw) : ErrnoReadable mA os → ErrnoReadable mB os :=
  dm_errno_le hl.2.2.2.2.2.1 (touchesBlock_nil _) (by
    rintro (e | e | e)
    · exact dm_owned_ne_errno hl.1 hl.2.1 (b := dw.stBid) (by simp [DeflateWitness.ownedList]) e.symm
    · exact dm_owned_ne_errno hl.1 hl.2.1 (b := dw.pbufBid) (by simp [DeflateWitness.ownedList]) e.symm
    · exact dm_owned_ne_errno hl.1 hl.2.1 (b := dw.headBid) (by simp [DeflateWitness.ownedList]) e.symm)

theorem dm_localH_blk {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {mA mB : Mem} {os : OSState}
    {sb : BlockId} {soff : Int64} {dw : DeflateWitness}
    (hl : DMLocalH prog gEnv m0 os0 mA mB os sb soff dw) {b : BlockId} (hs : (mA.blocks b).isSome = true)
    (h1 : b ≠ dw.stBid) (h2 : b ≠ dw.pbufBid) (h3 : b ≠ dw.headBid) : mB.blocks b = mA.blocks b :=
  hl.2.2.2.2.2.1.2.2.1 b hs (touchesBlock_nil _) (by rintro (h | h | h) <;> contradiction) id

theorem dm_localH_ro {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {mA mB : Mem} {os : OSState}
    {sb : BlockId} {soff : Int64} {dw : DeflateWitness}
    (hl : DMLocalH prog gEnv m0 os0 mA mB os sb soff dw) (hinvA : DeflateStateInv prog.tags gEnv mA (.ptr sb soff) dw)
    {b : BlockId} {blk : Block} (hb : mA.blocks b = some blk) (hp : blk.perm = .ro) : mB.blocks b = some blk := by
  have hne : ∀ x ∈ dw.ownedList, b ≠ x := by
    intro x hx e; subst e
    obtain ⟨blk', hb', _, hp'⟩ := hinvA.owned_heap b hx
    rw [hb] at hb'; cases hb'; rw [hp] at hp'; cases hp'
  rw [dm_localH_blk hl (by simp [hb]) (hne _ (by simp [DeflateWitness.ownedList]))
    (hne _ (by simp [DeflateWitness.ownedList])) (hne _ (by simp [DeflateWitness.ownedList]))]
  exact hb

/-- Touched ranges as mutated blocks. -/
theorem dm_le_blocks {m m' : Mem} {os : OSState} {mr : List (BlockId × Nat × Nat)} {mb S : BlockId → Prop}
    (h : LocalEffect m m' os os mr mb (fun _ => False) (fun _ => False))
    (hT : ∀ b, TouchesBlock mr b → S b) (hM : ∀ b, mb b → S b) :
    LocalEffect m m' os os [] S (fun _ => False) (fun _ => False) := by
  rcases h with ⟨hn, hos, hp, hm, hfr, hal⟩
  refine ⟨hn, hos, fun b hs _ hS hf => hp b hs (fun ht => hS (hT b ht)) (fun h => hS (hM b h)) hf, ?_, hfr, hal⟩
  intro b blk hb _ hf
  by_cases hX : TouchesBlock mr b ∨ mb b
  · obtain ⟨blk', h1, h2, _⟩ := hm b blk hb hX hf
    exact ⟨blk', h1, h2, fun hS => absurd (hX.elim (hT b) (hM b)) hS⟩
  · have e := hp b (by simp [hb]) (fun ht => hX (Or.inl ht)) (fun h => hX (Or.inr h)) hf
    rw [hb] at e
    exact ⟨blk, e, BlockMetaEq.refl _, fun _ _ _ => rfl⟩

/-- A stack-post fact whose mutated blocks are not stack blocks. -/
theorem dm_spp_false {m m' : Mem} {S : BlockId → Prop} (h : StackPostPreserved m m' S)
    (hS : ∀ b blk, S b → m.blocks b = some blk → blk.kind ≠ .stack) : StackPostPreserved m m' (fun _ => False) :=
  ⟨h.1, fun b blk hb hk => ⟨fun _ => (h.2 b blk hb hk).1 (fun hs => hS b blk hs hb hk), (h.2 b blk hb hk).2⟩⟩

theorem dm_step_hfl {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {mm m7 m8 m9 : Mem} {os : OSState}
    {sb : BlockId} {soff : Int64} {dw : DeflateWitness}
    (hinvm : DeflateStateInv prog.tags gEnv mm (.ptr sb soff) dw) (hsbo : sb ∉ dw.ownedList)
    (hsbrw : ∃ blk, mm.blocks sb = some blk ∧ blk.perm = .rw)
    (hdisj : ∀ nO, readField? prog.tags mm (.ptr sb soff) "z_stream_s" "next_out" = some nO →
      DisjointFrom nO (fun b => b ∈ dw.ownedList ∨ b = sb))
    (hobrw : ∀ nO aO ob, readField? prog.tags mm (.ptr sb soff) "z_stream_s" "next_out" = some nO →
      readNatField? prog.tags mm (.ptr sb soff) "z_stream_s" "avail_out" = some aO → aO ≠ 0 →
      PtrBlock nO = some ob → ∃ blk, mm.blocks ob = some blk ∧ blk.perm = .rw)
    (hl1 : DMLocalH prog gEnv m0 os0 mm m7 os sb soff dw)
    (hbv7 : ∀ bv, readNatField? prog.tags m7 (.ptr dw.stBid 0) "internal_state" "bi_valid" = some bv → bv < 8)
    (hfp : FrozenFlushPendingPost prog gEnv m0 os0 m7 os [.ptr sb soff] .void m8 os)
    (hl2 : DMLocal prog gEnv m0 os0 m8 m9 os sb soff dw) :
    DMStep prog gEnv m0 os0 mm m9 os sb soff dw := by
  have hstO : dw.stBid ∈ dw.ownedList := by simp [DeflateWitness.ownedList]
  have hpbO : dw.pbufBid ∈ dw.ownedList := by simp [DeflateWitness.ownedList]
  have hsbst : sb ≠ dw.stBid := fun e => hsbo (e ▸ hstO)
  have hsbpb : sb ≠ dw.pbufBid := fun e => hsbo (e ▸ hpbO)
  have hhdO : dw.headBid ∈ dw.ownedList := by simp [DeflateWitness.ownedList]
  have hsbhd : sb ≠ dw.headBid := fun e => hsbo (e ▸ hhdO)
  have hinv7 := hl1.2.1
  obtain ⟨sblk, hsblk, hsbp⟩ := hsbrw
  have hS7 : m7.blocks sb = mm.blocks sb := dm_localH_blk hl1 (by simp [hsblk]) hsbst hsbpb hsbhd
  obtain ⟨⟨_, _, _, sp, sbF, soffF, dwF, nO7, nO8, aO7, aO8, pend, pend', bv, bv', hargs, hpt, hinvA, hinv8, hacc8,
    hsf, hstf, s_no7, s_ao7, s_no8, s_ao8, hpd7, _, hbv7r, _, _, _, hlenA, _, _, hlenZ, hlenP, hpor8, hfp8, hspp8,
    _⟩, sbF', soffF', dwF', nOF, aOF, pendF, bvF, mrF, mbF, hargsF, hinvF, hnoF, haoF, hpdF, hbvF, hleF, _, hfpE⟩ := hfp
  injection hargs with e3 _; subst e3; injection hpt with e3 e4; subst e3 e4
  have e5 := deflateStateInv_unique_de hinv7 hinvA; subst e5
  have hbvlt := hbv7 _ hbv7r
  have h16 : ¬ bv = 16 := by omega
  have h8 : ¬ 8 ≤ bv := by omega
  simp only [h16, h8, ↓reduceIte, Nat.add_zero] at hlenA hlenZ hlenP hfp8 hspp8
  generalize hLd : min pend aO7 = L at hlenA hlenZ hlenP hfp8 hspp8
  have hLle : L ≤ aO7 := hLd ▸ Nat.min_le_right _ _
  have hsb8 : (m8.blocks sb).isSome = true := by
    obtain ⟨blk', hb', _⟩ := hpor8.1 sblk (by rw [hS7]; exact hsblk); simp [hb']
  have hS9' : m9.blocks sb = m8.blocks sb := dmt_local_blk hl2 hsb8 hsbst hsbpb
  have s_nom : readField? prog.tags mm (.ptr sb soff) "z_stream_s" "next_out" = some nO7 := by
    rw [← readField?_congr_block _ hS7]; exact s_no7
  have s_aom : readNatField? prog.tags mm (.ptr sb soff) "z_stream_s" "avail_out" = some aO7 := by
    rw [← readNatField?_congr_block _ hS7]; exact s_ao7
  have s_no9 : readField? prog.tags m9 (.ptr sb soff) "z_stream_s" "next_out" = some nO8 := by
    rw [readField?_congr_block _ hS9']; exact s_no8
  have s_ao9 : readNatField? prog.tags m9 (.ptr sb soff) "z_stream_s" "avail_out" = some aO8 := by
    rw [readNatField?_congr_block _ hS9']; exact s_ao8
  have hob_ne : ∀ b, PtrBlock nO7 = some b → b ≠ dw.stBid ∧ b ≠ dw.pbufBid ∧ b ≠ sb ∧ b ≠ dw.headBid := by
    intro b hb
    have h := hdisj nO7 s_nom b hb
    exact ⟨fun e => h (Or.inl (e ▸ hstO)), fun e => h (Or.inl (e ▸ hpbO)), fun e => h (Or.inr e),
      fun e => h (Or.inl (e ▸ hhdO))⟩
  have hob9 : ∀ b, PtrBlock nO7 = some b → (m8.blocks b).isSome = true → m9.blocks b = m8.blocks b :=
    fun b hb hs => dmt_local_blk hl2 hs (hob_ne b hb).1 (hob_ne b hb).2.1
  have hob7 : ∀ b, PtrBlock nO7 = some b → (mm.blocks b).isSome = true → m7.blocks b = mm.blocks b :=
    fun b hb hs => dm_localH_blk hl1 hs (hob_ne b hb).1 (hob_ne b hb).2.1 (hob_ne b hb).2.2.2
  refine ⟨hl2.1, hl2.2.1, fun h => ?_, ?_, ?_, ?_, ?_, fun w hw hw0 => ?_, fun b blk hb hp => ?_,
    nO7, nO8, aO7, aO8, s_nom, s_aom, s_no9, s_ao9, by omega, fun h => ?_, fun h => ?_, ?_, ?_, ?_, hl2.2.2.1,
    fun h => dmLocal_errno hl2 (hfpE (dmLocalH_errno hl1 h))⟩
  · exact StreamAccumulatorsInit.congr_block hS9' (hacc8 (StreamAccumulatorsInit.congr_block hS7 h))
  · rw [readField?_congr_block _ hS9', hsf "msg" (by simp), readField?_congr_block _ hS7]
  · rw [readField?_congr_block _ hS9', hsf "next_in" (by simp), readField?_congr_block _ hS7]
  · rw [readField?_congr_block _ hS9', hsf "avail_in" (by simp), readField?_congr_block _ hS7]
  · rw [hl2.2.2.2.1, hstf "gzhead" (by simp), hl1.2.2.2.1]
  · obtain ⟨w7, hw7, hw70⟩ := hl1.2.2.2.2.1 w hw hw0
    have hw8 : readIntField? prog.tags m8 (.ptr dw.stBid 0) "internal_state" "wrap" = some w7 := by
      unfold readIntField? at hw7 ⊢; rw [hstf "wrap" (by simp)]; exact hw7
    exact hl2.2.2.2.2.1 w7 hw8 hw70
  · -- read-only blocks
    have hb7 := dm_localH_ro hl1 hinvm hb hp
    have hne8 : ¬ (b = sb ∨ b = dw.stBid ∨ (False ∧ b = dw.pbufBid) ∨ (L > 0 ∧ PtrBlock nO7 = some b)) := by
      rintro (e | e | ⟨hf, _⟩ | ⟨hL0, e⟩)
      · subst e; rw [hsblk] at hb; cases hb; rw [hsbp] at hp; cases hp
      · subst e; obtain ⟨blk', hb', _, hp'⟩ := hinv7.owned_heap _ hstO
        rw [hb7] at hb'; cases hb'; rw [hp] at hp'; cases hp'
      · exact hf
      · obtain ⟨blk', hb', hp'⟩ := hobrw nO7 aO7 b s_nom s_aom (by omega) e
        rw [hb] at hb'; cases hb'; rw [hp] at hp'; cases hp'
    have hb8 : m8.blocks b = some blk := (hfp8.1 b (by simp [hb7]) hne8).trans hb7
    exact dmt_local_ro hl2 hinv8 hb8 hp
  · have hL0 : L = 0 := by omega
    rw [hlenZ hL0]
  · have hLpos : L > 0 := by omega
    obtain ⟨ob, ooff, hnOb, hnO8, hrd8, hpor8o, hwr8⟩ := hlenP hLpos
    subst hnOb
    obtain ⟨oblk, hob, _⟩ := hobrw _ aO7 ob s_nom s_aom (by omega) rfl
    have hm7 := hob7 ob rfl (by simp [hob])
    have hob8S : (m8.blocks ob).isSome = true := by
      obtain ⟨blk', hb', _⟩ := hpor8o.1 oblk (by rw [hm7]; exact hob); simp [hb']
    have hm9 := hob9 ob rfl hob8S
    have hLe : L = aO7 - aO8 := by omega
    refine ⟨ob, ooff, rfl, by rw [hnO8, hLe, show ((aO7 - aO8 : Nat) : Int) = (aO7 : Int) - aO8 by omega], ?_, ?_, ?_⟩
    · rw [← hLe]; exact readable_congr_dr (fun b hb => by cases hb; exact hm9) hrd8
    · exact (PreservesOutsideRange.of_blocks_eq hm7).trans (hpor8o.trans (PreservesOutsideRange.of_blocks_eq hm9))
    · exact hwr8.imp id (fun hw => writable_congr_dr (fun b hb => by rw [hnO8] at hb; cases hb; exact hm9) hw)
  · exact (PreservesOutsideRange.of_blocks_eq hS7).trans (hpor8.trans (PreservesOutsideRange.of_blocks_eq hS9'))
  · refine stackPost_trans_bl hl1.2.2.2.2.2.2 (stackPost_trans_bl hspp8 hl2.2.2.2.2.2.2 (fun b hb => hb)
      (fun b hb => hb.elim)) (fun b hb => hb.elim) (fun b hb => ?_)
    rcases hb with h | ⟨h1, h2⟩
    · exact Or.inl h
    · exact Or.inr ⟨by omega, h2⟩
  · have hle8 := localEffect_tighten_gen hleF hfp8
    refine LocalEffect.trans_noAlloc hl1.2.2.2.2.2.1
      (LocalEffect.trans_noAlloc hle8 hl2.2.2.2.2.2.1 (fun _ _ h => h) (fun _ _ h => h) (fun _ h => h)
        (fun _ h => h) (fun b hb => Or.inl hb) (fun b hb => Or.inr hb))
      (fun _ _ h => h) (fun _ _ h => h) (fun _ h => h) (fun _ h => h) ?_ ?_
    · rintro b (h | h | h)
      · exact Or.inr (Or.inl (h ▸ hstO))
      · exact Or.inr (Or.inl (h ▸ hpbO))
      · exact Or.inr (Or.inl (h ▸ hhdO))
    · rintro b ((h | h | ⟨hf, _⟩ | ⟨h1, h2⟩) | (h | h))
      · exact Or.inl h
      · exact Or.inr (Or.inl (h ▸ hstO))
      · exact hf.elim
      · exact Or.inr (Or.inr ⟨by omega, h2⟩)
      · exact Or.inr (Or.inl (h ▸ hstO))
      · exact Or.inr (Or.inl (h ▸ hpbO))


/-- `DMLocal` followed by `CLEAR_HASH` and the `lookahead == 0` reset is a `DMLocalH` step. -/
theorem dm_ch_localH {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0)
    {m2 mX m4 : Mem} {os : OSState} {sb : BlockId} {soff : Int64} {dw : DeflateWitness}
    (hl : DMLocal prog gEnv m0 os0 m2 mX os sb soff dw) (C : DMFpCtx prog mX sb soff dw) (hsbo : sb ∉ dw.ownedList)
    (hsn : readNatField? prog.tags mX (.ptr dw.stBid 0) "internal_state" "sym_next" = some 0)
    (hmav : readNatField? prog.tags mX (.ptr dw.stBid 0) "internal_state" "match_available" = some 0)
    (_hbv : ∀ bv, readIntField? prog.tags mX (.ptr dw.stBid 0) "internal_state" "bi_valid" = some bv → bv < 8)
    (hch : DMCHOut prog.tags mX m4 os dw) :
    DMLocalH prog gEnv m0 os0 m2 m4 os sb soff dw := by
  have hinv := hl.2.1
  obtain ⟨l4, i4, _, _⟩ := dm_ch_inv h hinv hl.1 C hsbo hsn hmav hch
  obtain ⟨hsize, m_h2, vals, W, hhs, hst2, hmut, hzero, shb, hsl, hcase⟩ := hch
  have hok_d := internalStateLayoutOK_of_init h
  have hcomp : StructSchemaComplete prog.tags internalStateSchema :=
    h.base.prog_tags_eq ▸ internalStateSchemaComplete
  have mst : dw.stBid ∈ dw.ownedList := by simp [DeflateWitness.ownedList]
  have mhd : dw.headBid ∈ dw.ownedList := by simp [DeflateWitness.ownedList]
  obtain ⟨stblk0, hstb0, hstk0, _⟩ := hinv.owned_heap _ mst
  obtain ⟨hdblk0, hhdb0, hhdk0, _⟩ := hinv.owned_heap _ mhd
  have hstb2 : m_h2.blocks dw.stBid = some stblk0 := hst2.trans hstb0
  obtain ⟨stblk4, hstb4⟩ := shb.sh.sAt.blk_some
  have hbo0 : StBytesOutside mX m_h2 dw.stBid 0 internalStateSchema [] := by
    intro b0 b hb0 hb
    rw [hstb2] at hb; rw [hstb0] at hb0; cases hb; cases hb0
    exact ⟨BlockMetaEq.refl _, fun _ _ => rfl⟩
  have hbo := StBytesOutside.trans ⟨_, hstb2⟩ hbo0 shb.bytesOut
  simp only [List.nil_append] at hbo
  have hD : dapiW_Disj W := by
    rcases hcase with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (unfold dapiW_Disj; decide)
  have hN := dapiW_stFrameW hok_d hcomp hbo hD hstb0 hstb4
  have hNN : ∀ g, g ∉ W → readNatField? prog.tags m4 (.ptr dw.stBid 0) "internal_state" g =
      readNatField? prog.tags mX (.ptr dw.stBid 0) "internal_state" g := fun g hg => by
    unfold readNatField?; rw [hN g hg]
  have hNI : ∀ g, g ∉ W → readIntField? prog.tags m4 (.ptr dw.stBid 0) "internal_state" g =
      readIntField? prog.tags mX (.ptr dw.stBid 0) "internal_state" g := fun g hg => by
    unfold readIntField?; rw [hN g hg]
  have hWs : ∀ g ∈ (["sym_next", "sym_end", "level", "bi_valid", "gzhead", "wrap"] : List String), g ∉ W := by
    rcases hcase with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> decide
  -- the effect
  have e1 : LocalEffect mX m_h2 os os [] (fun b => b = dw.headBid) (fun _ => False) (fun _ => False) :=
    dm_le_blocks (LocalEffect.of_memMutRange hmut (by simp [hhdb0]))
      (fun b ⟨r, hr, hrb⟩ => by simp only [List.mem_singleton] at hr; subst hr; exact hrb.symm) (fun _ h => h.elim)
  have e2 : LocalEffect m_h2 m4 os os [] (fun b => b = dw.stBid) (fun _ => False) (fun _ => False) :=
    dm_le_blocks shb.sh.eff
      (fun b ⟨r, hr, hrb⟩ => by simp only [List.mem_singleton] at hr; subst hr; exact hrb.symm) (fun _ h => h.elim)
  have e12 : LocalEffect mX m4 os os [] (fun b => b = dw.stBid ∨ b = dw.headBid) (fun _ => False) (fun _ => False) :=
    LocalEffect.trans_noAlloc e1 e2 (fun _ _ h => h) (fun _ _ h => h) (fun _ h => h) (fun _ h => h)
      (fun _ h => Or.inr h) (fun _ h => Or.inl h)
  have spp : StackPostPreserved mX m4 (fun _ => False) := by
    refine dm_spp_false (LocalEffect.to_stackPostPreserved e12 (mutSet := fun b => b = dw.stBid ∨ b = dw.headBid)
      (fun b hb => hb.elim (fun h => (touchesBlock_nil _ h).elim) id)) ?_
    rintro b blk (rfl | rfl) hb
    · rw [hstb0] at hb; cases hb; rw [hstk0]; decide
    · rw [hhdb0] at hb; cases hb; rw [hhdk0]; decide
  refine ⟨l4, i4, ?_, ?_, fun w hw hw0 => ?_,
    LocalEffect.trans_noAlloc hl.2.2.2.2.2.1 e12 (fun _ _ h => h) (fun _ _ h => h) (fun _ h => h) (fun _ h => h)
      (fun _ h => Or.imp_right Or.inl h) (fun _ h => h.imp id Or.inr),
    stackPost_trans_bl hl.2.2.2.2.2.2 spp (fun _ h => h) (fun _ h => h)⟩
  · -- slack
    intro sn se ss bs lv bv ma pl ml st lf r1 r2 r3 r4 r5 r6 r7 r8 r9 r10 r11
    have hWs2 : ∀ g ∈ (["match_available", "prev_length", "match_length", "status", "last_flush"] : List String),
        g ∉ W := by
      rcases hcase with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> decide
    rw [hNN _ (hWs _ (by simp))] at r1 r2
    rw [hNI _ (hWs _ (by simp))] at r5 r6
    rw [hNN _ (hWs2 _ (by simp))] at r8 r9
    rw [hNI _ (hWs2 _ (by simp))] at r7 r10 r11
    rcases hcase with ⟨rfl, _, z_ss, z_bs, _⟩ | ⟨rfl, _⟩
    · rw [z_ss] at r3; injection r3 with r3; subst r3
      rw [z_bs] at r4; injection r4 with r4; subst r4
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
        ⟨bs0, _, _, _, ss0, _, _, _, _, _, _, _, _, _, _, _, rbs, _, _, _, rss, _, _, _, _, _, _, _, _, _, _,
          _, _, _, hsub0, _⟩⟩ := hinv.1.2.2.2.2.2.2.2.2.2.2.2.2.1
      obtain ⟨i1, i2, i3, i4, _, _, i7, i8, i9, i10⟩ := hl.2.2.1 sn se ss0 bs0 lv bv ma pl ml st lf r1 r2 rss rbs r5 r6
        r7 r8 r9 r10 r11
      have hma0 : ma ≤ 0 := by
        have := dm_int_le_nat r7 hmav; omega
      refine ⟨i1, by push_cast; omega, i3, i4, fun h0 => ?_, fun h1 => by omega, i7, i8, i9, i10.1,
        fun hs => ⟨(i10.2.1 hs).1, by simp, (i10.2.1 hs).2.2⟩, fun hs => (hNN "lookahead" (by decide)).trans (i10.2.2 hs)⟩
      rw [hsn] at r1; injection r1 with r1; exact absurd r1.symm h0
    · rw [hNN _ (by decide)] at r3; rw [hNI _ (by decide)] at r4
      obtain ⟨j1, j2, j3, j4, j5, j6, j7, j8, j9, j10, j11, j12⟩ :=
        hl.2.2.1 sn se ss bs lv bv ma pl ml st lf r1 r2 r3 r4 r5 r6 r7 r8 r9 r10 r11
      exact ⟨j1, j2, j3, j4, j5, j6, j7, j8, j9, j10, j11, fun hs => (hNN "lookahead" (by decide)).trans (j12 hs)⟩
  · rw [hN _ (hWs _ (by simp))]; exact hl.2.2.2.1
  · obtain ⟨w1, hw1, hw10⟩ := hl.2.2.2.2.1 w hw hw0
    exact ⟨w1, (hNI _ (hWs _ (by simp))).trans hw1, hw10⟩

end Zlib.Proof.DeflateMain

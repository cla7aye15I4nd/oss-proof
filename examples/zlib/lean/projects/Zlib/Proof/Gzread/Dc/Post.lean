import Zlib.Proof.Gzread.Dc.TailInv

/-! # `gz_decomp` (4): the coherent post at the function exit (`Zlib.Proof.GzreadDcPost`) -/

namespace Zlib.Proof.GzreadDc
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof Zlib.Proof.GzlibCore
  Zlib.Proof.Gzread
set_option maxRecDepth 200000

/-- State facts at a loop exit (`GzdState` without `avail_out > 0` and the write window). -/
def GzdExitSt (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (m : Mem) (os : OSState) (gw : GzWitness)
    (had : Nat) (ob : BlockId) (ooff : Int64) (m2 : Mem) (os2 : OSState) (gw2 : GzWitness) (aout2 : Nat) : Prop :=
  GzReadStepPre prog gEnv m0 os0 m2 os2 gw2 ∧
  FrozenGzReadStepPost prog gEnv m0 os0 m os gw (fun b => PtrBlock (.ptr ob ooff) = some b) m2 os2 gw2 ∧
  readNatField? prog.tags m2 (.ptr gw.gzBid 136) "z_stream_s" "avail_out" = some aout2 ∧ aout2 ≤ had ∧
  readField? prog.tags m2 (.ptr gw.gzBid 136) "z_stream_s" "next_out" = some (gzdOutPtr ob ooff (had - aout2)) ∧
  (had - aout2 = 0 ∨ Readable m2 (.ptr ob ooff) (had - aout2)) ∧
  PreservesOutsideRange m m2 ob ooff had ∧
  ¬ (ob = gw2.gzBid ∨ ob = gw2.pathBid ∨ gw2.msg? = some ob ∨ ob = os2.errnoBlk ∨
      os2.strerrorBlk = some ob ∨ gw2.in? = some ob ∨ ob ∈ GzWitness.streamOwnedList gw2.stream?) ∧
  readNatField? prog.tags m2 (.ptr gw.gzBid 0) "gz_state" "size" =
    readNatField? prog.tags m (.ptr gw.gzBid 0) "gz_state" "size" ∧
  readNatField? prog.tags m2 (.ptr gw.gzBid 0) "gzFile_s" "have" = some 0 ∧
  readIntField? prog.tags m2 (.ptr gw.gzBid 0) "gzFile_s" "pos" =
    readIntField? prog.tags m (.ptr gw.gzBid 0) "gzFile_s" "pos" ∧
  readIntField? prog.tags m2 (.ptr gw.gzBid 0) "gz_state" "skip" =
    readIntField? prog.tags m (.ptr gw.gzBid 0) "gz_state" "skip" ∧
  gw2.out? = gw.out? ∧ gw2.in? = gw.in? ∧
  (∀ rb, os.readBudget = some rb → ∃ rb', os2.readBudget = some rb' ∧ rb' ≤ rb) ∧
  (os.readBudget.isSome = true → os2.readBudget.isSome = true)

theorem gzd_exitSt_of_state {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m : Mem} {os : OSState} {gw : GzWitness} {had : Nat} {ob : BlockId} {ooff : Int64}
    {m2 : Mem} {os2 : OSState} {gw2 : GzWitness} {aout2 : Nat}
    (hS : GzdState prog gEnv m0 os0 m os gw had ob ooff m2 os2 gw2 aout2) :
    GzdExitSt prog gEnv m0 os0 m os gw had ob ooff m2 os2 gw2 aout2 := by
  obtain ⟨S, F, hao, _, hle, hno, hrd, _, hpor, hdj, hsz, _, hhave, hpos, hskip, hout, hin, hb1, hb2, _⟩ := hS
  exact ⟨S, F, hao, hle, hno, hrd, hpor, hdj, hsz, hhave, hpos, hskip, hout, hin, hb1, hb2⟩

/-- The coherent post from the exit state and the tail stores (abstracted as a gz-only effect with known field
values at the final memory). -/
theorem gzd_post_of {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0)
    {m : Mem} {os : OSState} {gw : GzWitness} {had : Nat} {ob : BlockId} {ooff : Int64}
    {m2 : Mem} {os2 : OSState} {gw2 : GzWitness} {aout2 : Nat} {mF : Mem} {mr : List (BlockId × Nat × Nat)}
    (hE : GzdEntry prog gEnv m0 os0 m os gw had ob ooff)
    (hX : GzdExitSt prog gEnv m0 os0 m os gw had ob ooff m2 os2 gw2 aout2)
    (heff : OSLocalEffect m2 mF os2 os2 mr (fun _ => False) (fun _ => False) (fun _ => False))
    (honly : ∀ r ∈ mr, r.1 = gw.gzBid)
    (hblk : ∀ b, b ≠ gw.gzBid → mF.blocks b = m2.blocks b)
    (hgzm : ∀ blk, m2.blocks gw.gzBid = some blk → ∃ blk', mF.blocks gw.gzBid = some blk' ∧ BlockMetaEq blk blk')
    (hZS : ∀ fld, readField? prog.tags mF (.ptr gw.gzBid 136) "z_stream_s" fld =
      readField? prog.tags m2 (.ptr gw.gzBid 136) "z_stream_s" fld)
    (hGS : ∀ fld, fld ≠ "strm" → fld ≠ "junk" → fld ≠ "how" → fld ≠ "x" →
      readField? prog.tags mF (.ptr gw.gzBid 0) "gz_state" fld = readField? prog.tags m2 (.ptr gw.gzBid 0) "gz_state" fld)
    (hjunkF : ∃ j, readIntField? prog.tags mF (.ptr gw.gzBid 0) "gz_state" "junk" = some j ∧ -1 ≤ j ∧ j ≤ 1)
    (hhowF : ∃ hw, readIntField? prog.tags mF (.ptr gw.gzBid 0) "gz_state" "how" = some hw ∧ (hw = 0 ∨ hw = 2))
    (hhaveF : readNatField? prog.tags mF (.ptr gw.gzBid 0) "gzFile_s" "have" = some (had - aout2))
    (hnextF : readField? prog.tags mF (.ptr gw.gzBid 0) "gzFile_s" "next" = some (.ptr ob ooff))
    (hposF : readField? prog.tags mF (.ptr gw.gzBid 0) "gzFile_s" "pos" =
      readField? prog.tags m2 (.ptr gw.gzBid 0) "gzFile_s" "pos")
    {rF : BitVec 32} (hrF : rF.toInt = 0 ∨ rF.toInt = -1)
    (hP : rF.toInt = 0 → had - aout2 = 0 →
      ((∃ eof', readIntField? prog.tags mF (.ptr gw.gzBid 0) "gz_state" "eof" = some eof' ∧ eof' ≠ 0) ∧
        readNatField? prog.tags mF (.ptr gw.gzBid 136) "z_stream_s" "avail_in" = some 0) ∨
      (readIntField? prog.tags mF (.ptr gw.gzBid 0) "gz_state" "how" = some 0 ∧
        ∀ rb, os.readBudget = some rb →
          ∃ rb', os2.readBudget = some rb' ∧
            (rb' < rb ∨
              (rb' = rb ∧
                ∀ availIn0 availIn',
                  readNatField? prog.tags m (.ptr gw.gzBid 136) "z_stream_s" "avail_in" = some availIn0 →
                  readNatField? prog.tags mF (.ptr gw.gzBid 136) "z_stream_s" "avail_in" = some availIn' →
                  availIn' ≤ availIn0 ∧
                  ((∃ iw, gw.stream? = some (.inl iw) ∧
                      readNatField? prog.tags m (.ptr iw.stBid 0) "inflate_state" "mode" = some 16180 ∧
                      readNatField? prog.tags m (.ptr iw.stBid 0) "inflate_state" "bits" = some 0) →
                    availIn' < availIn0))))) :
    FrozenGzDecompPostCoh prog gEnv m0 os0 m os [.ptr gw.gzBid 0] (.int .i32 rF) mF os2 := by
  intro gwX hargs hpreX
  have hgX : gw.gzBid = gwX.gzBid := by
    simp only [List.cons.injEq, Val.ptr.injEq, and_true] at hargs; exact hargs
  have eX := GzStateInvBase.gzr_witness_unique hE.1.2.1 hpreX.2.1 hgX hE.1.2.2.1
  subst eX
  obtain ⟨S2, F2, hao, hle, hno, hrd, hpor, hdj, hsz, hhave, hpos, hskip, hout, hin, hb1, hb2⟩ := hX
  have hg2 : gw2.gzBid = gw.gzBid := F2.1.2.2.1
  obtain ⟨sz, hsz0, hsz8⟩ := hE.2.1
  have hown : ∀ b ∈ gw.ownedList, (m.blocks b).isSome = true := fun b hb => by
    obtain ⟨blk, h1, _⟩ := hE.1.2.1.owned_heap b hb; rw [h1]; rfl
  rw [← hg2] at hblk hgzm hZS hGS hjunkF hhowF hhaveF hnextF hposF hsz hhave hno hao
  have hpre2 := S2
  obtain ⟨hlib, hinv, hmode, hfresh, _, hms⟩ := S2
  have hinv0 := hinv
  have hgzown : gw2.gzBid ∈ gw2.ownedList := by simp [GzWitness.ownedList]
  have hgz0 := (hfresh _ hgzown).1
  have hsz2 : readNatField? prog.tags m2 (.ptr gw2.gzBid 0) "gz_state" "size" = some sz := by
    rw [hsz, hg2]; exact hsz0
  rcases hinv with ⟨hnd, _, ⟨_, _, _, _⟩, _, mode, _, size, _, _, _, _, _, _, _, _, xHv, xPs,
    r1, _, r3, _, _, _, _, _, _, _, _, r12, r13, _, _, _, _, _, _, _, b8, _, _, _, _, _, c14, _⟩
  rw [hmode] at r1; cases r1
  rw [hsz2] at r3; cases r3
  obtain ⟨_, inBid, outBid, iw, inBlk, outBlk, hin2, hout2, hst, hinb, _, _, _, _, _, _, _, _, _, _, _, hiw,
    hacc0, hhead0, hsmsg, hnext, _⟩ := c14 ⟨by omega, rfl⟩
  have hnotiw : gw2.gzBid ∉ iw.ownedList := gzr_notin_stream hnd hst (by simp)
  have hisi : InflateStateInv prog.tags gEnv mF (.ptr gw2.gzBid 136) iw := by
    refine InflateStateInv.congr_blocks_x (x := gw2.gzBid) rfl (fun b hb => hblk b (fun e => hnotiw (e ▸ hb)))
      ⟨hZS "state", hZS "zalloc", hZS "zfree", hZS "opaque"⟩ (fun b _ _ _ _ hb => hblk b hb) ?_ ?_ hiw
    · intro b hlu he
      obtain ⟨b', blk, hlu', hm0b, _⟩ := h.lenfix_prop
      rw [hlu] at hlu'; cases hlu'; subst he
      rw [hm0b] at hgz0; cases hgz0
    · intro b hlu he
      obtain ⟨b', blk, hlu', hm0b, _⟩ := h.distfix_prop
      rw [hlu] at hlu'; cases hlu'; subst he
      rw [hm0b] at hgz0; cases hgz0
  have hstne : iw.stBid ≠ gw2.gzBid := fun e => hnotiw (by rw [← e]; simp [InflateWitness.ownedList])
  obtain ⟨xPos, hxp⟩ : ∃ xPos, readIntField? prog.tags m (.ptr gw.gzBid 0) "gzFile_s" "pos" = some xPos := by
    rw [← hpos, hg2.symm]; exact ⟨_, r13⟩
  have hentpos := hE.2.2.2.2.2.2.2.2.2 xPos hxp
  have hx0 : xHv = 0 := by rw [hhave] at r12; cases r12; rfl
  subst hx0
  have hxPs : xPs = xPos := by
    have : readIntField? prog.tags m2 (.ptr gw2.gzBid 0) "gzFile_s" "pos" = some xPos := by rw [hg2, hpos]; exact hxp
    rw [this] at r13; cases r13; rfl
  subst hxPs
  have inv3 := gzd_inv_after_tail (iw' := iw) (m4 := mF) hinv0 hst rfl (Or.inl rfl) hsz2 (by omega) hmode hhave
    (fun b _ hb _ _ _ => hblk b hb)
    (fun ob' blk ho hb => by
      have hobne : ob' ≠ gw2.gzBid := (gw_owned_other_ne hnd (b := ob') (by simp [ho])).2.1
      exact ⟨blk, (hblk ob' hobne).trans hb, rfl, rfl, rfl, rfl⟩)
    hgzm hhaveF (fun xp hxp' => by
      rw [r13] at hxp'; cases hxp'
      constructor <;> omega) hhowF (fun fld a b c d => hGS fld a b c d) hjunkF hposF
    (fun h0 => by rw [gzd_readNat_congr (hZS "avail_in")]; exact h0)
    (fun inB inBk hin' hinb' => by
      rw [hin2] at hin'; cases hin'; rw [hinb] at hinb'; cases hinb'
      obtain ⟨nextIn, availIn, h1, h2, h3⟩ := hnext
      exact ⟨nextIn, availIn, by rw [hZS "next_in"]; exact h1, by rw [gzd_readNat_congr (hZS "avail_in")]; exact h2, h3⟩)
    hisi
    ⟨by obtain ⟨t, ht⟩ := hacc0.1; exact ⟨t, by rw [gzd_readNat_congr (hZS "total_in")]; exact ht⟩,
     by obtain ⟨t, ht⟩ := hacc0.2.1; exact ⟨t, by rw [gzd_readNat_congr (hZS "total_out")]; exact ht⟩,
     by obtain ⟨t, ht⟩ := hacc0.2.2.1; exact ⟨t, by rw [gzd_readNat_congr (hZS "adler")]; exact ht⟩,
     by obtain ⟨t, ht⟩ := hacc0.2.2.2; exact ⟨t, by rw [gzd_readInt_congr (hZS "data_type")]; exact ht⟩⟩
    (by rw [readField?_congr_block prog.tags (hblk _ hstne)]; exact hhead0)
    (by
      obtain ⟨smsg, hsm, hsh⟩ := hsmsg
      refine ⟨smsg, by rw [hZS "msg"]; exact hsm, ?_⟩
      rcases hsh with h0 | ⟨mb, mblk, rfl, hmb, hk, hp, mlen, hl⟩
      · exact Or.inl h0
      · have hmbne : mb ≠ gw2.gzBid := fun e => by
          subst e; obtain ⟨gzb, hgzb, hgzk, _⟩ := hinv0.2.1
          rw [hgzb] at hmb; cases hmb; rw [hgzk] at hk; cases hk
        exact Or.inr ⟨mb, mblk, rfl, (hblk mb hmbne).trans hmb, hk, hp, mlen,
          strlenAt_congr_block (hblk mb hmbne) hl⟩)
  have egw : ({ gw2 with stream? := some (.inl iw) } : GzWitness) = gw2 := by
    cases gw2; simp only at hst ⊢; rw [hst]
  rw [egw] at inv3
  have hmode3 : readIntField? prog.tags mF (.ptr gw2.gzBid 0) "gz_state" "mode" = some 7247 := by
    rw [gzd_readInt_congr (hGS "mode" (by decide) (by decide) (by decide) (by decide))]; exact hmode
  have FT := gzd_stepPost_of_gzOnlyC hpre2 heff (fun r hr => (honly r hr).trans hg2.symm) inv3 hmode3
    (fun size hs hp hmo old hold mb hmb => hms size
      (by rw [← gzd_readNat_congr (hGS "size" (by decide) (by decide) (by decide) (by decide))]; exact hs) hp hmode
      old hold mb (by rw [← hZS "msg"]; exact hmb))
  have FF := gzd_stepPost_mono (fun b hb => by rcases hb with hb | hb; exact hb; exact hb.elim)
    (gzd_stepPost_transC hown F2 FT)
  have hkob : mF.blocks ob = m2.blocks ob := hblk ob (fun e => hdj (Or.inl e))
  have hAO : readNatField? prog.tags mF (.ptr gw2.gzBid 136) "z_stream_s" "avail_out" = some aout2 := by
    rw [gzd_readNat_congr (hZS "avail_out")]; exact hao
  have hPOS : readIntField? prog.tags mF (.ptr gw2.gzBid 0) "gzFile_s" "pos" =
      readIntField? prog.tags m (.ptr gw.gzBid 0) "gzFile_s" "pos" := by
    rw [gzd_readInt_congr hposF, hg2]; exact hpos
  have hSKIP : readIntField? prog.tags mF (.ptr gw2.gzBid 0) "gz_state" "skip" =
      readIntField? prog.tags m (.ptr gw.gzBid 0) "gz_state" "skip" := by
    rw [gzd_readInt_congr (hGS "skip" (by decide) (by decide) (by decide) (by decide)), hg2]; exact hskip
  have hSIZE : readNatField? prog.tags mF (.ptr gw2.gzBid 0) "gz_state" "size" =
      readNatField? prog.tags m (.ptr gw.gzBid 0) "gz_state" "size" := by
    rw [gzd_readNat_congr (hGS "size" (by decide) (by decide) (by decide) (by decide)), hsz2, hsz0]
  refine ⟨rF, gw2, .ptr ob ooff, rfl, ⟨.ptr ob ooff, had, had - aout2, aout2, hrF, hE.2.2.2.1, hE.2.2.2.2.1,
    hhaveF, hAO, hle, rfl, hnextF, ?_, fun ob' ooff' he => ?_, hPOS, hSKIP, hout, hin, hSIZE,
    fun h0 h1 => by rw [hg2]; exact hP h0 h1, hb1, hb2, FF.1⟩, hE.2.2.2.1, FF⟩
  · rcases hrd with h0 | h0
    · exact Or.inl h0
    · exact Or.inr (gzd_readable_congr hkob h0)
  · simp only [Val.ptr.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    exact gzd_por_congr hkob hpor

end Zlib.Proof.GzreadDc

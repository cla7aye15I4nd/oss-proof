import Zlib.Proof.Trees.Flush.Block.Init

/-!
# `_tr_flush_block` stage (vi): `if (last) bi_windup(s)` (`Zlib.Proof.TreesFlushBlockWindup`)

Helpers for the `bi_windup` step (`tfb_readNat_bi_valid`).

HAND-OFF (stage vi remaining): prove `tfb_done_of_windup` — from `TfbDone`/`TfbBits` after
`init_block`, `BiWindupPre` (via `tfb_inv_of_done`, `deflateCore_bitStream_setup`) and preservation
of `TfbDone` by `bi_windup` (`BitStreamHeap.pbuf_post_facts`, `readVal_st_unchanged_range`); then
`htail` of `tfbRest_of_stages` from `tfb_tail_vc` + `tfb_done_of_init` + `tfb_post_of_done` with
`J3 := TfbArmDone`. Still open: `J0` (after the prologue), stages (ii)-(v) establishing it / `TfbArmDone`.
-/

namespace Zlib.Proof.TreesFlushBlock

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Trees Zlib.Proof Zlib.Proof.TreesCore
  Zlib.Proof.TreesBuild

theorem tfb_readNat_bi_valid {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) {m : Mem} {stBid : BlockId} {z : Int}
    (hz : readIntField? prog.tags m (.ptr stBid 0) "internal_state" "bi_valid" = some z) (hlo : 0 ≤ z) :
    readNatField? prog.tags m (.ptr stBid 0) "internal_state" "bi_valid" = some z.toNat := by
  have ⟨hb1, hb2, hrv⟩ := readVal_i32_of_readIntField?_schema (internalStateLayoutOK_of_init h) rfl fd_bi_valid rfl hz
  have hfl : fieldLayout? prog.tags (.structTy "internal_state") "bi_valid" = some (5940, .int .i32) := by
    have h0 := (internalStateLayoutOK_of_init h).fieldLayoutSome _ (StructSchema.field?_mem fd_bi_valid).1
    rwa [show internalStateSchema.ty = .structTy "internal_state" from rfl] at h0
  unfold readNatField? readField?; simp only [hfl, bind, Option.bind]
  rw [hrv]; simp only [IntKind.signed, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  have hti : (BitVec.ofInt IntKind.i32.bits z).toInt = z := by
    simp only [IntKind.bits, BitVec.toInt_ofInt]; exact Int.bmod_eq_of_le (by omega) (by omega)
  simp only [hti, hlo, ↓reduceIte]

def tfbBsNames : List String := ["bi_buf", "bi_valid", "bi_used", "pending"]

theorem tfb_post_not_bs : ∀ fld ∈ tfbPostFields, fld ∉ tfbBsNames := by decide
theorem tfb_core_not_bs : ∀ fld ∈ tfbCoreFields, fld ∉ tfbBsNames := by decide

/-- **`bi_windup` step.** -/
theorem tfb_done_of_windup {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0)
    {m m4 : Mem} {os : OSState} {dw : DeflateWitness} {sb : BlockId} {soff : Int64}
    (hwin_st : dw.winBid ≠ dw.stBid) (hprev_st : dw.prevBid ≠ dw.stBid) (hhead_st : dw.headBid ≠ dw.stBid)
    (hwin_pb : dw.winBid ≠ dw.pbufBid) (hprev_pb : dw.prevBid ≠ dw.pbufBid) (hhead_pb : dw.headBid ≠ dw.pbufBid)
    (hsb_st : sb ≠ dw.stBid) (hsb_pb : sb ≠ dw.pbufBid)
    (hinv : DeflateStateInv prog.tags gEnv m (.ptr sb soff) dw)
    (hstat : ∃ st, readIntField? prog.tags m (.ptr dw.stBid 0) "internal_state" "status" = some st ∧
      113 ≤ st)
    (hlvl_or : ∀ level matches0,
      readIntField? prog.tags m (.ptr dw.stBid 0) "internal_state" "level" = some level →
      readNatField? prog.tags m (.ptr dw.stBid 0) "internal_state" "matches" = some matches0 →
      level ≠ 0 ∨ matches0 = 0)
    (hpo : readField? prog.tags m (.ptr dw.stBid 0) "internal_state" "pending_out" = some (.ptr dw.pbufBid 0))
    (hdone : TfbDone prog gEnv m0 os0 m os dw sb soff m4) (hbits : TfbBits prog.tags m4 dw) :
    BiWindupPre prog m4 os [.ptr dw.stBid 0] ∧
    ∀ m5, BiWindupPost prog m4 os [.ptr dw.stBid 0] .void m5 os →
      TfbDone prog gEnv m0 os0 m os dw sb soff m5 := by
  have hinv4 := tfb_inv_of_done hinv hstat hlvl_or hdone
  have hcomp : StructSchemaComplete prog.tags internalStateSchema :=
    h.base.prog_tags_eq ▸ internalStateSchemaComplete
  rcases hdone with ⟨hlib, hmeta, hwin, hprev, hhead, hstrm, hacc, hpor, hpostF, hcoreF, hdesc, htree,
    hpbuf, hsymt, hmat0, hsn0, hfp, hspp, hnhl, heff⟩
  rcases hpbuf with ⟨litBuf, pbsz, pOutOff, pend, symNext, symEnd, optLen, staticLen, matches_, biBuf,
    biValid, biUsed, pblk, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14,
    d1, d2, d3, d4, d5, d6, d7, d8, _, _, _, _, hpblk, hpk, hpp, hpsz, hpal, hby, _⟩
  have hpo4 := (hpostF "pending_out" (by decide)).trans hpo
  have hpOut0 : pOutOff = 0 := by
    have e := f4.symm.trans hpo4
    injection e with e1; injection e1 with _ e2
    have := congrArg Int64.toInt e2
    rw [TreesBuild.int64_ofNat_toInt pOutOff (by omega)] at this
    exact Int.ofNat_inj.mp this
  subst hpOut0
  have hsn00 : symNext = 0 := Option.some.inj (f7.symm.trans hsn0)
  subst hsn00
  have hbvN := tfb_readNat_bi_valid h f13 d7
  have hbvz : ((biValid.toNat : Nat) : Int) = biValid := Int.toNat_of_nonneg d7
  have hcap := hbits pend pbsz biValid f5 f2 f13
  obtain ⟨biBuf', pblk', hne, hstAt, hpb_rv, hpend_rv, hbb_rv, hbv_rv, hpblk', hprw, hpsz', hple, hbv16,
    hpbszlt⟩ := deflateCore_bitStream_setup h hinv4.1 f5 hbvN f2
  refine ⟨⟨dw.stBid, dw.pbufBid, pbsz, pend, biBuf', biValid.toNat, rfl, hne, hstAt, hpb_rv, hpend_rv,
    hbb_rv, hbv_rv, ⟨pblk', hpblk', hprw, hpsz'⟩, hple, hbv16, hpbszlt, fun _ => by omega,
    fun _ => by omega⟩, ?_⟩
  intro m5 hpost5
  rcases hpost5 with ⟨_, _, stBid', pbufBid', pbsz', pend', biBuf'', bv', harg, hpend_rv', _, hbv_rv',
    _, ⟨bu, hbu⟩, sh⟩
  have hst' : stBid' = dw.stBid := by injection harg with e; injection e with e1; exact e1.symm
  subst hst'
  have hpend_eq : pend' = pend := by
    have heq := hpend_rv'.symm.trans hpend_rv; injection heq with hv; injection hv with _ hbv_eq
    have h1 := congrArg BitVec.toNat hbv_eq
    have hlt1 : pend' < 2 ^ 64 := by have := sh.pendMono; have := sh.pendLe; have := sh.pbszLt; omega
    have hlt2 : pend < 2 ^ 64 := by omega
    simp only [IntKind.bits, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at h1
    exact h1
  subst pend'
  have hbv_eq : bv' = biValid.toNat := by
    have heq := hbv_rv'.symm.trans hbv_rv; injection heq with hv; injection hv with _ hbv_eq
    have h1 := congrArg BitVec.toInt hbv_eq
    have := sh.bvLe
    simp only [IntKind.bits, BitVec.toInt_ofInt] at h1
    rw [Int.bmod_eq_of_le (by omega) (by omega), Int.bmod_eq_of_le (by omega) (by omega)] at h1
    omega
  subst hbv_eq
  obtain ⟨s4, hs4⟩ := hstAt.blk_some
  have hpbuf_eq : pbufBid' = dw.pbufBid := by
    have hpb2' := sh.sAt.readField fd_pending_buf (by vc_field_vals_tac)
    have hpb_init : Sem.readVal prog.tags m4 dw.stBid 16 (.ptr (.typedef "Bytef" (.typedef "Byte" (.int .u8)))) =
        some (.ptr pbufBid' 0) := by
      have := sh.readVal_st_unchanged_range hs4 (off := 16) (ty := .ptr (.typedef "Bytef" (.typedef "Byte" (.int .u8))))
        (fun i hi => outsideStFields_of_bitStream
          (fun w hw => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hw ⊢; rcases hw with rfl | rfl | rfl | rfl <;> simp)
          (by rw [show (16 : Int64).toInt = 16 from rfl]; rw [sizeofTy_ptr] at hi; omega)
          (by rw [show (16 : Int64).toInt = 16 from rfl]; rw [sizeofTy_ptr] at hi; omega))
      rw [← this]; simpa using hpb2'
    have heq := hpb_init.symm.trans hpb_rv; injection heq with hptr; exact (Val.ptr.inj hptr).1
  subst hpbuf_eq
  have he := sh.eff_blocks_both
  have hother : ∀ b, (m4.blocks b).isSome = true → b ≠ dw.stBid → b ≠ dw.pbufBid → m5.blocks b = m4.blocks b :=
    fun b hs h1 h2 => he.2.2.1 b hs (fun ht => touchesBlock_nil _ ht)
      (fun hh => by rcases hh with hh | hh; exact h1 hh; exact h2 hh) id
  have hown := hinv.1.owned_heap
  have hmemb : ∀ x : BlockId, x = dw.winBid ∨ x = dw.prevBid ∨ x = dw.headBid ∨ x = dw.stBid ∨ x = dw.pbufBid →
      x ∈ dw.ownedList := by
    intro x hx; simp only [DeflateWitness.ownedList, List.mem_cons, List.not_mem_nil, or_false]
    rcases hx with rfl | rfl | rfl | rfl | rfl <;> simp
  have hblk_eq : ∀ x, x = dw.winBid ∨ x = dw.prevBid ∨ x = dw.headBid → m4.blocks x = m.blocks x →
      x ≠ dw.stBid → x ≠ dw.pbufBid → m5.blocks x = m.blocks x := by
    intro x hx he4 h1 h2
    obtain ⟨b, hb, _⟩ := hown x (hmemb x (by rcases hx with h | h | h <;> simp [h]))
    exact (hother x (by rw [he4, hb]; rfl) h1 h2).trans he4
  have hsb4 : m5.blocks sb = m4.blocks sb := by
    obtain ⟨sbk, hsbk⟩ := Option.isSome_iff_exists.mp (DeflateStateInvCore.strm_blk_some h hinv.1)
    obtain ⟨b4, hb4, _⟩ := hpor.2 sbk hsbk
    exact hother sb (by rw [hb4]; rfl) hsb_st hsb_pb
  have hrv5 : ∀ off ty, 212 ≤ off → off + sizeofTy prog.tags ty ≤ 5900 →
      Sem.readVal prog.tags m5 dw.stBid (Int64.ofNat off) ty =
        Sem.readVal prog.tags m4 dw.stBid (Int64.ofNat off) ty := by
    intro off ty hlo hhi
    refine sh.readVal_st_unchanged_range hs4 (fun i hi => ?_)
    have hoff : (Int64.ofNat off).toInt = (off : Int) := TreesBuild.int64_ofNat_toInt off (by omega)
    rw [hoff, Int.toNat_natCast]
    exact outsideStFields_of_bitStream (fun w hw => hw) (by omega) (by omega)
  have hrf5 : ∀ fld, fld ∉ tfbBsNames →
      readField? prog.tags m5 (.ptr dw.stBid 0) "internal_state" fld =
        readField? prog.tags m4 (.ptr dw.stBid 0) "internal_state" fld :=
    fun fld hn => sh.readField?_unchanged hcomp hs4 hn
  have hrn5 : ∀ fld, fld ∉ tfbBsNames →
      readNatField? prog.tags m5 (.ptr dw.stBid 0) "internal_state" fld =
        readNatField? prog.tags m4 (.ptr dw.stBid 0) "internal_state" fld :=
    fun fld hn => by unfold readNatField?; rw [hrf5 fld hn]
  have hri5 : ∀ fld, fld ∉ tfbBsNames →
      readIntField? prog.tags m5 (.ptr dw.stBid 0) "internal_state" fld =
        readIntField? prog.tags m4 (.ptr dw.stBid 0) "internal_state" fld :=
    fun fld hn => by unfold readIntField?; rw [hrf5 fld hn]
  have hsz16 : sizeofTy prog.tags (.int .u16) = 2 := by rw [sizeofTy_int]; rfl
  have hsz8 : sizeofTy prog.tags (.int .u8) = 1 := by rw [sizeofTy_int]; rfl
  have hsz32 : sizeofTy prog.tags (.int .i32) = 4 := by rw [sizeofTy_int]; rfl
  obtain ⟨pend5, hp5e⟩ : ∃ p5, p5 = pend + (if 8 < biValid.toNat then 2 else if 0 < biValid.toNat then 1 else 0) :=
    ⟨_, rfl⟩
  rw [← hp5e] at sh
  have hpend5_le : pend5 ≤ pbsz := by
    rw [hp5e]; split
    · omega
    · split <;> omega
  have hpend5_ge : pend ≤ pend5 := by rw [hp5e]; omega
  obtain ⟨pblk5, hp5, hmeta5, _, hnew, hold⟩ := sh.pbuf_post_facts hpblk
  have hpend5_rd : readNatField? prog.tags m5 (.ptr dw.stBid 0) "internal_state" "pending" = some pend5 := by
    unfold readNatField?
    rw [sh.sAt.readField?_eq rfl fd_pending (by vc_field_vals_tac)]
    simp [IntKind.signed, IntKind.bits, Nat.mod_eq_of_lt (by omega : pend5 < 2 ^ 64)]
  have hbv5_rd : readIntField? prog.tags m5 (.ptr dw.stBid 0) "internal_state" "bi_valid" = some 0 := by
    unfold readIntField?
    rw [sh.sAt.readField?_eq rfl fd_bi_valid (by vc_field_vals_tac)]
    rfl
  have hbb5_rd : readNatField? prog.tags m5 (.ptr dw.stBid 0) "internal_state" "bi_buf" = some 0 := by
    unfold readNatField?
    rw [sh.sAt.readField?_eq rfl fd_bi_buf (by vc_field_vals_tac)]
    rfl
  rcases htree with ⟨⟨lmc, dmc, blmc, hl, hm, r1, r2, r3, r4, r5, c1, c2, c3, c4⟩, h573, h61, h39, h16, h5308⟩
  rcases hsymt with ⟨lb, sn, ol, sl, pb, g1, g2, g3, g4, _, e1, e2, e3, _, hL, hD, hB⟩
  have hsn0' : sn = 0 := Option.some.inj (g2.symm.trans hsn0)
  subst hsn0'
  obtain ⟨sth, hsth, hstk, _⟩ := hinv4.1.owned_heap dw.stBid (hmemb _ (by simp))
  obtain ⟨pbh, hpbh, hpbk, _⟩ := hinv4.1.owned_heap dw.pbufBid (hmemb _ (by simp))
  refine ⟨sh.libGlobalsOk hlib, fun s0 hs0 => ?_,
    hblk_eq _ (Or.inl rfl) hwin hwin_st hwin_pb, hblk_eq _ (Or.inr (Or.inl rfl)) hprev hprev_st hprev_pb,
    hblk_eq _ (Or.inr (Or.inr rfl)) hhead hhead_st hhead_pb,
    fun fld hf => (readField?_congr_block prog.tags hsb4).trans (hstrm fld hf),
    fun ha => (hacc ha).congr_block hsb4,
    hpor.trans (PreservesOutsideRange.of_blocks_eq hsb4),
    fun fld hf => (hrf5 fld (tfb_post_not_bs fld hf)).trans (hpostF fld hf),
    fun fld hf => (hrf5 fld (tfb_core_not_bs fld hf)).trans (hcoreF fld hf),
    fun off hoff el => by
      have hlo : 2904 ≤ off ∧ off ≤ 2968 := by
        simp only [tfbDescOffs, List.mem_cons, List.not_mem_nil, or_false] at hoff
        rcases hoff with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      exact (hrv5 off _ (by omega) (by rw [sizeofTy_ptr]; omega)).trans (hdesc off hoff el),
    ⟨⟨lmc, dmc, blmc, hl, hm,
      (hrv5 2912 _ (by decide) (by rw [hsz32]; decide)).trans r1,
      (hrv5 2936 _ (by decide) (by rw [hsz32]; decide)).trans r2,
      (hrv5 2960 _ (by decide) (by rw [hsz32]; decide)).trans r3,
      (hri5 _ (by decide)).trans r4, (hri5 _ (by decide)).trans r5, c1, c2, c3, c4⟩,
     fun i hi => let ⟨fc, dl, a, b⟩ := h573 i hi
       ⟨fc, dl, (hrv5 _ _ (by omega) (by rw [hsz16]; omega)).trans a, (hrv5 _ _ (by omega) (by rw [hsz16]; omega)).trans b⟩,
     fun i hi => let ⟨fc, dl, a, b⟩ := h61 i hi
       ⟨fc, dl, (hrv5 _ _ (by omega) (by rw [hsz16]; omega)).trans a, (hrv5 _ _ (by omega) (by rw [hsz16]; omega)).trans b⟩,
     fun i hi => let ⟨fc, dl, a, b⟩ := h39 i hi
       ⟨fc, dl, (hrv5 _ _ (by omega) (by rw [hsz16]; omega)).trans a, (hrv5 _ _ (by omega) (by rw [hsz16]; omega)).trans b⟩,
     fun i hi => by obtain ⟨bv, a⟩ := h16 i hi; exact ⟨bv, (hrv5 _ _ (by omega) (by rw [hsz16]; omega)).trans a⟩,
     fun i hi => by obtain ⟨bv, a⟩ := h5308 i hi; exact ⟨bv, (hrv5 _ _ (by omega) (by rw [hsz8]; omega)).trans a⟩⟩,
    ⟨litBuf, pbsz, 0, pend5, 0, symEnd, optLen, staticLen, matches_, 0, 0, bu, pblk5,
      (hrn5 _ (by decide)).trans f1, (hrn5 _ (by decide)).trans f2, (hrf5 _ (by decide)).trans f3,
      (hrf5 _ (by decide)).trans f4, hpend5_rd, (hrf5 _ (by decide)).trans f6, (hrn5 _ (by decide)).trans f7,
      (hrn5 _ (by decide)).trans f8, (hrn5 _ (by decide)).trans f9, (hrn5 _ (by decide)).trans f10,
      (hrn5 _ (by decide)).trans f11, hbb5_rd, hbv5_rd, hbu,
      d1, d2, d3, d4, d5, by omega, by decide, by decide, fun _ => rfl, fun hh => absurd hh (by decide),
      fun hh => absurd hh (by decide), fun hh => absurd hh (by decide),
      hp5, hmeta5.2.2.2.1.trans hpk, hmeta5.2.2.1.trans hpp, by rw [hmeta5.1]; exact hpsz,
      by rw [hmeta5.2.1]; exact hpal,
      fun j hj => by
        by_cases hjp : j < pend
        · rw [hold (0 + j) (by omega)]; exact hby j hjp
        · exact hnew (0 + j) (by omega) (by omega),
      fun j hj => absurd hj (Nat.not_lt_zero _)⟩,
    ⟨lb, 0, ol, sl, pblk5, (hrn5 _ (by decide)).trans g1, (hrn5 _ (by decide)).trans g2,
      (hrn5 _ (by decide)).trans g3, (hrn5 _ (by decide)).trans g4, hp5, e1, e2, e3,
      fun k hk => absurd hk (by simp),
      fun i hi => (hrv5 _ _ (by omega) (by rw [hsz16]; omega)).trans (hL i hi),
      fun i hi => (hrv5 _ _ (by omega) (by rw [hsz16]; omega)).trans (hD i hi),
      fun i hi => (hrv5 _ _ (by omega) (by rw [hsz16]; omega)).trans (hB i hi)⟩,
    (hrn5 _ (by decide)).trans hmat0, (hrn5 _ (by decide)).trans hsn0,
    tfb_fp_trans hfp (sh.framePreserved (allowed := fun b => b = dw.stBid ∨ b = dw.pbufBid)
      (fun b hb => hb.imp id (·.2))) (fun b hb => Or.inr hb),
    (hspp.trans (sh.stackPostPreserved ⟨sth, hsth, hstk⟩ ⟨pbh, hpbh, hpbk⟩)).mono (fun b hb => hb.elim id False.elim),
    fun b blk hb hk => ?_,
    tfb_le_trans_noAlloc heff he (fun _ _ x => x) (fun b i x => absurd x (inMutRanges_nil b i)) (fun _ x => x)
      (fun b x => absurd x (touchesBlock_nil b)) (fun _ x => x) (fun _ x => x)⟩
  · obtain ⟨s4', hs4', a1, a2, a3, a4⟩ := hmeta s0 hs0
    rw [hs4] at hs4'; cases hs4'
    obtain ⟨s5, hs5, b1, b2, b3, b4, _⟩ := sh.stBlk_meta hs4
    exact ⟨s5, hs5, b1.trans a1, b2.trans a2, b3.trans a3, b4.trans a4⟩
  · rcases sh.noHeapLeak b blk hb hk with h4 | hf
    · by_cases hsp : b = dw.stBid ∨ b = dw.pbufBid
      · obtain ⟨bb, hbb, _⟩ := hown b (hmemb b (by rcases hsp with h | h <;> simp [h]))
        exact Or.inl (by rw [hbb]; rfl)
      · rw [hother b h4 (fun e => hsp (Or.inl e)) (fun e => hsp (Or.inr e))] at hb
        exact hnhl b blk hb hk
    · exact hf.elim

end Zlib.Proof.TreesFlushBlock

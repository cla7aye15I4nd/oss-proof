import Zlib.Proof.Trees.Flush.Block.ArmPos

/-!
# `_tr_flush_block`: `TfbArmDone` after a bit-stream arm from a prepared state
(`Zlib.Proof.TreesFlushBlockArmExt`)

`TfbArmPre` is `TfbArmDone` without the bit-capacity conjunct; `tfb_armDone_ext` extends it by a
`BitStreamHeap` (the arm's `send_bits` / `_tr_stored_block` / `send_all_trees` / `compress_block`).
-/

namespace Zlib.Proof.TreesFlushBlock

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Trees Zlib.Proof Zlib.Proof.TreesCore
  Zlib.Proof.TreesBuild

/-- `TfbArmDone` without `TfbBits`. -/
def TfbArmPre (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (m : Mem) (os : OSState) (dw : DeflateWitness) (sb : BlockId) (soff : Int64) (m3 : Mem) : Prop :=
  LibGlobalsOk prog gEnv m0 os0 m3 os ∧
  (∃ s0 s3, m.blocks dw.stBid = some s0 ∧ m3.blocks dw.stBid = some s3 ∧ BlockMetaEq s0 s3 ∧
    s3.kind = .heap ∧ s3.perm = .rw ∧ 5968 ≤ s3.size ∧ s3.baseAddr.toNat % 8 = 0) ∧
  m3.blocks dw.winBid = m.blocks dw.winBid ∧
  m3.blocks dw.prevBid = m.blocks dw.prevBid ∧
  m3.blocks dw.headBid = m.blocks dw.headBid ∧
  (∀ fld ∈ tfbStrmFields,
    readField? prog.tags m3 (.ptr sb soff) "z_stream_s" fld = readField? prog.tags m (.ptr sb soff) "z_stream_s" fld) ∧
  (StreamAccumulatorsInit prog.tags m (.ptr sb soff) → StreamAccumulatorsInit prog.tags m3 (.ptr sb soff)) ∧
  PreservesOutsideRange m m3 sb soff 112 ∧
  (∀ fld ∈ tfbPostFields,
    readField? prog.tags m3 (.ptr dw.stBid 0) "internal_state" fld =
      readField? prog.tags m (.ptr dw.stBid 0) "internal_state" fld) ∧
  (∀ fld ∈ tfbCoreFields,
    readField? prog.tags m3 (.ptr dw.stBid 0) "internal_state" fld =
      readField? prog.tags m (.ptr dw.stBid 0) "internal_state" fld) ∧
  (∀ off ∈ tfbDescOffs, ∀ el,
    Sem.readVal prog.tags m3 dw.stBid (Int64.ofNat off) (.ptr el) =
      Sem.readVal prog.tags m dw.stBid (Int64.ofNat off) (.ptr el)) ∧
  TfbTreeRegion prog.tags m3 dw ∧ TfbPbufPart prog.tags m3 dw ∧
  FramePreserved m m3 (fun b => b = sb ∨ b = dw.stBid ∨ b = dw.pbufBid) ∧
  StackPostPreserved m m3 (fun b => b = sb) ∧
  NoHeapLeak m m3 (fun _ => False) ∧
  LocalEffect m m3 os os [(sb, soff.toInt.toNat, soff.toInt.toNat + 112)]
    (fun b => b = dw.stBid ∨ b = dw.pbufBid) (fun _ => False) (fun _ => False)

theorem tfb_armDone_ext {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0)
    {m m4 m' : Mem} {os : OSState} {dw : DeflateWitness} {sb : BlockId} {soff : Int64}
    {pbsz pend pend' : Nat} {biBuf' : BV16} {bv' : Nat}
    (hinv : DeflateStateInv prog.tags gEnv m (.ptr sb soff) dw) (hsb_own : sb ∉ dw.ownedList)
    (hpo : readField? prog.tags m (.ptr dw.stBid 0) "internal_state" "pending_out" = some (.ptr dw.pbufBid 0))
    (harm : TfbArmPre prog gEnv m0 os0 m os dw sb soff m4)
    (hpbsz : readNatField? prog.tags m4 (.ptr dw.stBid 0) "internal_state" "pending_buf_size" = some pbsz)
    (hpend : readNatField? prog.tags m4 (.ptr dw.stBid 0) "internal_state" "pending" = some pend)
    (sh : BitStreamHeap prog.tags m4 os m' os dw.stBid dw.pbufBid pbsz pend pend' biBuf' bv' tfbBsNames)
    (hbu : ∃ bu, readIntField? prog.tags m' (.ptr dw.stBid 0) "internal_state" "bi_used" = some bu)
    (hcap : 8 * pend' + bv' ≤ 8 * pbsz) :
    TfbArmDone prog gEnv m0 os0 m os dw sb soff m' := by
  have hcomp : StructSchemaComplete prog.tags internalStateSchema :=
    h.base.prog_tags_eq ▸ internalStateSchemaComplete
  obtain ⟨hwin_st, hprev_st, hhead_st, _, hwin_pb, hprev_pb, hhead_pb, hsb_st, hsb_pb⟩ :=
    tfb_distinct hinv hsb_own
  have hown := hinv.1.owned_heap
  have hmemb : ∀ x : BlockId, x = dw.winBid ∨ x = dw.prevBid ∨ x = dw.headBid ∨ x = dw.stBid ∨ x = dw.pbufBid →
      x ∈ dw.ownedList := by
    intro x hx; simp only [DeflateWitness.ownedList, List.mem_cons, List.not_mem_nil, or_false]
    rcases hx with rfl | rfl | rfl | rfl | rfl <;> simp
  rcases harm with ⟨hlib4, ⟨s00, s0, hs00, hs0, hmeta0, hk0, hp0, hsz0, _⟩, hwin4, hprev4, hhead4, hstrm4, hacc4,
    hpor4, hpost4, hcore4, hdesc4, htree4, hpbuf4, hfp4, hspp4, hnhl4, heff4⟩
  have he := sh.eff_blocks_both
  have hother : ∀ b, (m4.blocks b).isSome = true → b ≠ dw.stBid → b ≠ dw.pbufBid → m'.blocks b = m4.blocks b :=
    fun b hs h1 h2 => he.2.2.1 b hs (fun ht => touchesBlock_nil _ ht)
      (fun hh => by rcases hh with hh | hh; exact h1 hh; exact h2 hh) id
  have hblk_eq : ∀ x, x = dw.winBid ∨ x = dw.prevBid ∨ x = dw.headBid → m4.blocks x = m.blocks x →
      x ≠ dw.stBid → x ≠ dw.pbufBid → m'.blocks x = m.blocks x := by
    intro x hx he4 h1 h2
    obtain ⟨b, hb, _⟩ := hown x (hmemb x (by rcases hx with h | h | h <;> simp [h]))
    exact (hother x (by rw [he4, hb]; rfl) h1 h2).trans he4
  have hsbE : m'.blocks sb = m4.blocks sb := by
    obtain ⟨sbk, hsbk⟩ := Option.isSome_iff_exists.mp (DeflateStateInvCore.strm_blk_some h hinv.1)
    obtain ⟨b4, hb4, _⟩ := hpor4.2 sbk hsbk
    exact hother sb (by rw [hb4]; rfl) hsb_st hsb_pb
  have hrv5 : ∀ off ty, 212 ≤ off → off + sizeofTy prog.tags ty ≤ 5900 →
      Sem.readVal prog.tags m' dw.stBid (Int64.ofNat off) ty =
        Sem.readVal prog.tags m4 dw.stBid (Int64.ofNat off) ty := by
    intro off ty hlo hhi
    refine sh.readVal_st_unchanged_range hs0 (fun i hi => ?_)
    have hoff : (Int64.ofNat off).toInt = (off : Int) := TreesBuild.int64_ofNat_toInt off (by omega)
    rw [hoff, Int.toNat_natCast]
    exact outsideStFields_of_bitStream (fun w hw => hw) (by omega) (by omega)
  have hrf5 : ∀ fld, fld ∉ tfbBsNames →
      readField? prog.tags m' (.ptr dw.stBid 0) "internal_state" fld =
        readField? prog.tags m4 (.ptr dw.stBid 0) "internal_state" fld :=
    fun fld hn => sh.readField?_unchanged hcomp hs0 hn
  have hrn5 : ∀ fld, fld ∉ tfbBsNames →
      readNatField? prog.tags m' (.ptr dw.stBid 0) "internal_state" fld =
        readNatField? prog.tags m4 (.ptr dw.stBid 0) "internal_state" fld :=
    fun fld hn => by unfold readNatField?; rw [hrf5 fld hn]
  have hri5 : ∀ fld, fld ∉ tfbBsNames →
      readIntField? prog.tags m' (.ptr dw.stBid 0) "internal_state" fld =
        readIntField? prog.tags m4 (.ptr dw.stBid 0) "internal_state" fld :=
    fun fld hn => by unfold readIntField?; rw [hrf5 fld hn]
  have hsz16 : sizeofTy prog.tags (.int .u16) = 2 := by rw [sizeofTy_int]; rfl
  have hsz8 : sizeofTy prog.tags (.int .u8) = 1 := by rw [sizeofTy_int]; rfl
  have hsz32 : sizeofTy prog.tags (.int .i32) = 4 := by rw [sizeofTy_int]; rfl
  rcases htree4 with ⟨hmc, h573, h61, h39, h16, h5308⟩
  have hpbuf := hpbuf4
  rcases hpbuf with ⟨litBuf, pbufSize, pOutOff, pending, symNext, symEnd, optLen, staticLen, matches_, biBuf,
    biValid, biUsed, pblk, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14,
    d1, d2, d3, d4, d5, d6, d7, d8, _, _, _, _, hpblk, hpk, hpp, hpsz, hpal, hby, hsy⟩
  have hpbE : pbufSize = pbsz := Option.some.inj (f2.symm.trans hpbsz)
  subst pbsz
  have hpdE : pending = pend := Option.some.inj (f5.symm.trans hpend)
  subst pend
  have hpOut0 : pOutOff = 0 := by
    have e := f4.symm.trans ((hpost4 "pending_out" (by decide)).trans hpo)
    injection e with e1; injection e1 with _ e2
    have := congrArg Int64.toInt e2
    rw [TreesBuild.int64_ofNat_toInt pOutOff (by omega)] at this
    exact Int.ofNat_inj.mp this
  subst hpOut0
  have hp'le := sh.pendLe
  have hp'ge := sh.pendMono
  have hbv'16 := sh.bvLe
  obtain ⟨pblk5, hp5, hmeta5, _, hnew, hold⟩ := sh.pbuf_post_facts hpblk
  have hpend5_rd : readNatField? prog.tags m' (.ptr dw.stBid 0) "internal_state" "pending" = some pend' := by
    unfold readNatField?
    rw [sh.sAt.readField?_eq rfl fd_pending (by vc_field_vals_tac)]
    simp [IntKind.signed, IntKind.bits, Nat.mod_eq_of_lt (by omega : pend' < 2 ^ 64)]
  have hbv5_rd : readIntField? prog.tags m' (.ptr dw.stBid 0) "internal_state" "bi_valid" = some (bv' : Int) := by
    unfold readIntField?
    rw [sh.sAt.readField?_eq rfl fd_bi_valid (by vc_field_vals_tac)]
    simp only [bind, Option.bind, IntKind.bits, BitVec.toInt_ofInt]
    rw [Int.bmod_eq_of_le (by omega) (by omega)]
  have hbb5_rd : readNatField? prog.tags m' (.ptr dw.stBid 0) "internal_state" "bi_buf" = some biBuf'.toNat := by
    unfold readNatField?
    rw [sh.sAt.readField?_eq rfl fd_bi_buf (by vc_field_vals_tac)]
    rfl
  obtain ⟨bu, hbu⟩ := hbu
  obtain ⟨s5, hs5, b1, b2, b3, b4, b5⟩ := sh.stBlk_meta hs0
  have hpbheap4 : ∃ pb, m4.blocks dw.pbufBid = some pb ∧ pb.kind = .heap :=
    ⟨pblk, hpblk, hpk⟩
  refine ⟨sh.libGlobalsOk hlib4,
    ⟨s00, s5, hs00, hs5, hmeta0.trans ⟨b1, b2, b3, b4, b5⟩, b4.trans hk0, b3.trans hp0, by rw [b1]; exact hsz0,
      tfb_base8 sh.sAt s5 hs5⟩,
    hblk_eq _ (Or.inl rfl) hwin4 hwin_st hwin_pb, hblk_eq _ (Or.inr (Or.inl rfl)) hprev4 hprev_st hprev_pb,
    hblk_eq _ (Or.inr (Or.inr rfl)) hhead4 hhead_st hhead_pb,
    fun fld hf => (readField?_congr_block prog.tags hsbE).trans (hstrm4 fld hf),
    fun ha => (hacc4 ha).congr_block hsbE,
    hpor4.trans (PreservesOutsideRange.of_blocks_eq hsbE),
    fun fld hf => (hrf5 fld (tfb_post_not_bs fld hf)).trans (hpost4 fld hf),
    fun fld hf => (hrf5 fld (tfb_core_not_bs fld hf)).trans (hcore4 fld hf),
    fun off hoff el => by
      have hlo : 2904 ≤ off ∧ off ≤ 2968 := by
        simp only [tfbDescOffs, List.mem_cons, List.not_mem_nil, or_false] at hoff
        rcases hoff with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      exact (hrv5 off _ (by omega) (by rw [sizeofTy_ptr]; omega)).trans (hdesc4 off hoff el),
    ?_, ?_, ?_,
    tfb_fp_trans hfp4 (sh.framePreserved (allowed := fun b => b = dw.stBid ∨ b = dw.pbufBid)
      (fun b hb => hb.imp id (·.2))) (fun b hb => Or.inr hb),
    (hspp4.trans (sh.stackPostPreserved ⟨s0, hs0, hk0⟩ hpbheap4)).mono (fun b hb => hb.elim id False.elim),
    fun b blk hb hk => ?_,
    tfb_le_trans_noAlloc heff4 he (fun _ _ x => x) (fun b i x => absurd x (inMutRanges_nil b i)) (fun _ x => x)
      (fun b x => absurd x (touchesBlock_nil b)) (fun _ x => x) (fun _ x => x)⟩
  · rcases hmc with ⟨lmc, dmc, blmc, hl, hm, r1, r2, r3, r4, r5, c1, c2, c3, c4⟩
    exact ⟨⟨lmc, dmc, blmc, hl, hm,
      (hrv5 2912 _ (by decide) (by rw [hsz32]; decide)).trans r1,
      (hrv5 2936 _ (by decide) (by rw [hsz32]; decide)).trans r2,
      (hrv5 2960 _ (by decide) (by rw [hsz32]; decide)).trans r3,
      (hri5 _ (by decide)).trans r4, (hri5 _ (by decide)).trans r5, c1, c2, c3, c4⟩,
     fun i hi => by
       obtain ⟨fc, dl, a, b⟩ := h573 i hi
       exact ⟨fc, dl, (hrv5 _ _ (by omega) (by rw [hsz16]; omega)).trans a, (hrv5 _ _ (by omega) (by rw [hsz16]; omega)).trans b⟩,
     fun i hi => by
       obtain ⟨fc, dl, a, b⟩ := h61 i hi
       exact ⟨fc, dl, (hrv5 _ _ (by omega) (by rw [hsz16]; omega)).trans a, (hrv5 _ _ (by omega) (by rw [hsz16]; omega)).trans b⟩,
     fun i hi => by
       obtain ⟨fc, dl, a, b⟩ := h39 i hi
       exact ⟨fc, dl, (hrv5 _ _ (by omega) (by rw [hsz16]; omega)).trans a, (hrv5 _ _ (by omega) (by rw [hsz16]; omega)).trans b⟩,
     fun i hi => by obtain ⟨bv, a⟩ := h16 i hi; exact ⟨bv, (hrv5 _ _ (by omega) (by rw [hsz16]; omega)).trans a⟩,
     fun i hi => by obtain ⟨bv, a⟩ := h5308 i hi; exact ⟨bv, (hrv5 _ _ (by omega) (by rw [hsz8]; omega)).trans a⟩⟩
  · exact ⟨litBuf, pbufSize, 0, pend', symNext, symEnd, optLen, staticLen, matches_, biBuf'.toNat, bv', bu, pblk5,
      (hrn5 _ (by decide)).trans f1, (hrn5 _ (by decide)).trans f2, (hrf5 _ (by decide)).trans f3,
      (hrf5 _ (by decide)).trans f4, hpend5_rd, (hrf5 _ (by decide)).trans f6, (hrn5 _ (by decide)).trans f7,
      (hrn5 _ (by decide)).trans f8, (hrn5 _ (by decide)).trans f9, (hrn5 _ (by decide)).trans f10,
      (hrn5 _ (by decide)).trans f11, hbb5_rd, hbv5_rd, hbu,
      d1, d2, d3, d4, d5, by omega, by omega, by omega, fun _ => rfl, fun _ => rfl,
      fun hh => by omega, fun hh => by omega,
      hp5, hmeta5.2.2.2.1.trans hpk, hmeta5.2.2.1.trans hpp, by rw [hmeta5.1]; exact hpsz,
      by rw [hmeta5.2.1]; exact hpal,
      fun j hj => by
        by_cases hjp : j < pending
        · rw [hold (0 + j) (by omega)]; exact hby j hjp
        · exact hnew (0 + j) (by omega) (by omega),
      fun j hj => by
        by_cases hin : pending ≤ litBuf + j ∧ litBuf + j < pend'
        · exact hnew _ hin.1 hin.2
        · rw [hold _ hin]; exact hsy j hj⟩
  · intro p q z e1 e2 e3
    have := Option.some.inj (e1.symm.trans hpend5_rd)
    have := Option.some.inj (e2.symm.trans ((hrn5 _ (by decide)).trans f2))
    have := Option.some.inj (e3.symm.trans hbv5_rd)
    subst_vars; omega
  · rcases sh.noHeapLeak b blk hb hk with h4 | hf
    · by_cases hsp : b = dw.stBid ∨ b = dw.pbufBid
      · obtain ⟨bb, hbb, _⟩ := hown b (hmemb b (by rcases hsp with h | h <;> simp [h]))
        exact Or.inl (by rw [hbb]; rfl)
      · rw [hother b h4 (fun e => hsp (Or.inl e)) (fun e => hsp (Or.inr e))] at hb
        exact hnhl4 b blk hb hk
    · exact hf.elim

end Zlib.Proof.TreesFlushBlock

import Zlib.Proof.Trees.Flush.Block.LazyFrame

/-!
# `_tr_flush_block` under the Lazy invariant: windup, entry, stages, tail (`Zlib.Proof.TreesFlushBlockLazyTail`)

Copies over the Lazy invariant of `tfb_done_of_windup` (`TreesFlushBlockWindup`), `TfbRestObl` /
`trFlushBlock_vcFn_of_rest` (`TreesFlushBlockEntry`), `tfbRest_of_stages` (`TreesFlushBlockStages`),
`TfbJ3` / `tfb_htail` (`TreesFlushBlockTailGlue`) and `TfbProObl` / `TfbArmObl` (`TreesFlushBlockSpec`).
-/

namespace Zlib.Proof.TreesFlushBlockLazy

section
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Trees Zlib.Proof Zlib.Proof.TreesCore
  Zlib.Proof.TreesBuild
open Zlib.Proof.TreesFlushBlock
open Zlib.Proof.TreesFlushBlockLazy

/-- **`bi_windup` step.** -/
theorem tfb_done_of_windup {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0)
    {m m4 : Mem} {os : OSState} {dw : DeflateWitness} {sb : BlockId} {soff : Int64}
    (hwin_st : dw.winBid ≠ dw.stBid) (hprev_st : dw.prevBid ≠ dw.stBid) (hhead_st : dw.headBid ≠ dw.stBid)
    (hwin_pb : dw.winBid ≠ dw.pbufBid) (hprev_pb : dw.prevBid ≠ dw.pbufBid) (hhead_pb : dw.headBid ≠ dw.pbufBid)
    (hsb_st : sb ≠ dw.stBid) (hsb_pb : sb ≠ dw.pbufBid)
    (hinv : DeflateStateInvLazy prog.tags gEnv m (.ptr sb soff) dw)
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
  have hown := (DeflateStateInvCoreLazy.owned_heap hinv.1)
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
    obtain ⟨sbk, hsbk⟩ := Option.isSome_iff_exists.mp (DeflateStateInvCoreLazy.strm_blk_some h hinv.1)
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
  obtain ⟨sth, hsth, hstk, _⟩ := (DeflateStateInvCoreLazy.owned_heap hinv4.1) dw.stBid (hmemb _ (by simp))
  obtain ⟨pbh, hpbh, hpbk, _⟩ := (DeflateStateInvCoreLazy.owned_heap hinv4.1) dw.pbufBid (hmemb _ (by simp))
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

end

section
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Trees Zlib.Proof
  Zlib.Proof.Math.Trees Zlib.Proof.TreesCore Zlib.Proof.TreesBuild
set_option maxHeartbeats 1600000
open Zlib.Proof.TreesFlushBlock
open Zlib.Proof.TreesFlushBlockLazy

/-- The VC of the four statements after the declarations. -/
def TfbRestObl {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) : Prop :=
  ∀ (m : Mem) (os : OSState) (dw : DeflateWitness) (bufPtr : Val) (storedLen : BV64) (last : BV32),
    TrFlushBlockPreLazy prog gEnv m0 os0 m os [.ptr dw.stBid 0, bufPtr, .int .u64 storedLen, .int .i32 last] →
    (bufPtr = .null ∨ ∃ pb poff, bufPtr = .ptr pb poff) →
    vcStmtListGen true prog zlibPointerConfig (trFlushBlockSpecEnv h userExt).toContracts gEnv .void
      (tfbK (TrFlushBlockPostLazyC prog gEnv m0 os0 m os
        [.ptr dw.stBid 0, bufPtr, .int .u64 storedLen, .int .i32 last]))
      { regs := tfbRegs0 dw.stBid bufPtr storedLen last, stack := [], mem := m, os := os } tfbRest

theorem trFlushBlock_vcFn_of_rest {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (hrest : TfbRestObl h userExt) :
    vcFn prog zlibPointerConfig (trFlushBlockSpecEnv h userExt)
      treesTU_fn__tr_flush_block trFlushBlockAnn
      (TrFlushBlockPreLazy prog gEnv m0 os0) (TrFlushBlockPostLazyC prog gEnv m0 os0) := by
  rw [vcFn_void rfl rfl]
  rintro m os _ hwt _ hpre
  have hpre' := hpre
  rcases hpre' with ⟨_, sPtr, bufPtr, storedLen, last, strmPtr, sb, soff, dw, _, _, _, _,
    rfl, _, rfl, _⟩
  have hbt : ValScalarTyped (.ptr (.typedef "charf" (.int .i8))) bufPtr :=
    hwt ({ name := "buf", ty := (CTy.typedef "charf" (CTy.int IntKind.i8)).ptr }, bufPtr)
      (by simp [treesTU_fn__tr_flush_block])
  have hr := hrest m os dw bufPtr storedLen last hpre hbt
  dsimp only [treesTU_fn__tr_flush_block, trFlushBlockAnn, annotateCStmt, annotateCStmtAux,
    annotateCStmtListAux, List.zip, List.zipWith, List.reverse, List.reverseAux, List.map]
  vc_zlib_env h
  rw [vcStmt_eq_vcStmtGen, vcStmtGen_block_cons_mk, vcStmtListGen_cons_mk]
  simp only [List.contains_nil, List.any_cons, List.any_nil, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
  rw [vcStmtGen_decls_mk]
  dsimp only [List.map]
  rw [vcDeclList_reg_none_mk]
  refine ⟨by simp; decide, by simp; decide, rfl, ?_⟩
  rw [vcDeclList_reg_none_mk]
  refine ⟨by simp; decide, by simp; decide, rfl, ?_⟩
  rw [vcDeclList_nil_mk]; dsimp only
  rw [vcStmtListGen_cons_mk, vcStmtGen_decl_mk, vcDeclList_reg_expr_mk, vcExprR_lit_mk]
  dsimp only [CTy.stripConst]
  refine vcCast_int_pure (k2 := .i32) rfl ⟨by rw [sizeofTy_int]; decide, by rw [alignofTy_int]; decide,
    rfl, ⟨_, rfl⟩, fun _ hsx => ?_⟩
  subst hsx; rw [vcDeclList_nil_mk]; dsimp only
  exact hr

end

section
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Trees Zlib.Proof Zlib.Proof.TreesCore
open Zlib.Proof.TreesFlushBlock
open Zlib.Proof.TreesFlushBlockLazy

theorem tfbRest_of_stages {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) (J0 J3 : TfbJoin)
    (hpro : ∀ m os dw bufPtr storedLen last,
      TrFlushBlockPreLazy prog gEnv m0 os0 m os [.ptr dw.stBid 0, bufPtr, .int .u64 storedLen, .int .i32 last] →
      vcStmtGen true prog zlibPointerConfig (trFlushBlockSpecEnv h userExt).toContracts gEnv .void
        (kJ (J0 m os dw bufPtr storedLen last))
        { regs := tfbRegs0 dw.stBid bufPtr storedLen last, stack := [], mem := m, os := os } tfbIf0)
    (harm : ∀ m os dw bufPtr storedLen last (s : SymState),
      TrFlushBlockPreLazy prog gEnv m0 os0 m os [.ptr dw.stBid 0, bufPtr, .int .u64 storedLen, .int .i32 last] →
      (bufPtr = .null ∨ ∃ pb poff, bufPtr = .ptr pb poff) →
      J0 m os dw bufPtr storedLen last s →
      vcStmtGen true prog zlibPointerConfig (trFlushBlockSpecEnv h userExt).toContracts gEnv .void
        (kJ (J3 m os dw bufPtr storedLen last)) s tfbIf3)
    (htail : ∀ m os dw bufPtr storedLen last (s : SymState),
      TrFlushBlockPreLazy prog gEnv m0 os0 m os [.ptr dw.stBid 0, bufPtr, .int .u64 storedLen, .int .i32 last] →
      J3 m os dw bufPtr storedLen last s →
      vcStmtListGen true prog zlibPointerConfig (trFlushBlockSpecEnv h userExt).toContracts gEnv .void
        (tfbK (TrFlushBlockPostLazyC prog gEnv m0 os0 m os
          [.ptr dw.stBid 0, bufPtr, .int .u64 storedLen, .int .i32 last])) s tfbTail) :
    TfbRestObl h userExt := by
  intro m os dw bufPtr storedLen last hpre hbt
  rw [tfbRest_eq, vcStmtListGen_cons_mk]
  refine vcStmtGen_mono (kJ_le _ _ (fun s hs => ?_)) (hpro m os dw bufPtr storedLen last hpre)
  rcases s with ⟨r, stk, ms, oss⟩
  dsimp only
  rw [tfbTail_eq, vcStmtListGen_cons_mk]
  refine vcStmtGen_mono (kJ_le _ _ (fun s3 hs3 => ?_)) (harm m os dw bufPtr storedLen last _ hpre hbt hs)
  have := htail m os dw bufPtr storedLen last s3 hpre hs3
  rw [tfbTail_eq] at this
  exact this

end

section
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Trees Zlib.Proof Zlib.Proof.TreesCore
  Zlib.Proof.TreesBuild
open Zlib.Proof.TreesFlushBlock
open Zlib.Proof.TreesFlushBlockLazy

/-- Join after the arm choice (before `init_block`). -/
def TfbJ3 (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) : TfbJoin :=
  fun m os dw bufPtr storedLen last s =>
    s.stack = [] ∧ s.os = os ∧
    (∃ v1 v2 v3, s.regs = ("max_blindex", v3, .int .i32) :: ("static_lenb", v2, .typedef "ulg" (.int .u64)) ::
        ("opt_lenb", v1, .typedef "ulg" (.int .u64)) :: tfbParamRegs dw.stBid bufPtr storedLen last) ∧
    ∃ sb soff dwI, dwI.stBid = dw.stBid ∧ DeflateStateInvLazy prog.tags gEnv m (.ptr sb soff) dwI ∧
      TfbArmDone prog gEnv m0 os0 m os dwI sb soff s.mem

theorem tfb_htail {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) :
    ∀ m os dw bufPtr storedLen last (s : SymState),
      TrFlushBlockPreLazy prog gEnv m0 os0 m os [.ptr dw.stBid 0, bufPtr, .int .u64 storedLen, .int .i32 last] →
      TfbJ3 prog gEnv m0 os0 m os dw bufPtr storedLen last s →
      vcStmtListGen true prog zlibPointerConfig (trFlushBlockSpecEnv h userExt).toContracts gEnv .void
        (tfbK (TrFlushBlockPostLazyC prog gEnv m0 os0 m os
          [.ptr dw.stBid 0, bufPtr, .int .u64 storedLen, .int .i32 last])) s tfbTail := by
  intro m os dw bufPtr storedLen last s hpre hJ
  rcases hpre with ⟨_, sPtr, bufPtr', storedLen', last', strmPtr, sb', soff', dw', lvl, pend, bv, pbsz,
    hargs, _, hsp, hstrm, hinv', _, hstatus, hlvl, _, hsb_own, hpo, _, _, _, _, hlvl0, _, _⟩
  subst hsp hstrm
  have hst' : dw'.stBid = dw.stBid := tfb_args_head hargs.symm
  rcases s with ⟨r, stk, ms, oss⟩
  rcases hJ with ⟨hstk, hos, ⟨v1, v2, v3, hr⟩, sb, soff, dwI, hstI, hinvI, harm⟩
  dsimp only at hstk hos hr harm
  subst hstk hos hr
  obtain ⟨es, ed⟩ := tfb_inv_unique hinvI hinv' (hstI.trans hst'.symm)
  injection es with e1 e2; subst e1 e2 ed
  have hdw : dwI.stBid = dw.stBid := hstI
  obtain ⟨hwin_st, hprev_st, hhead_st, hpb_st, hwin_pb, hprev_pb, hhead_pb, hsb_st, hsb_pb⟩ :=
    tfb_distinct hinvI hsb_own
  have hlvl_or : ∀ level matches0,
      readIntField? prog.tags m (.ptr dwI.stBid 0) "internal_state" "level" = some level →
      readNatField? prog.tags m (.ptr dwI.stBid 0) "internal_state" "matches" = some matches0 →
      level ≠ 0 ∨ matches0 = 0 := by
    intro level matches0 hl hm
    have hl' : level = lvl := Option.some.inj (hl.symm.trans hlvl)
    subst hl'
    by_cases hle : level ≤ 0
    · exact Or.inr (Option.some.inj (hm.symm.trans (hlvl0 hle).1))
    · exact Or.inl (by omega)
  obtain ⟨s0, s3, hs0, hs3, _, hk3, hp3, hsz3, hba3⟩ := harm.2.1
  rw [← hdw]
  refine tfb_tail_vc h userExt ⟨dwI.stBid, s3, rfl, hs3, hp3, hsz3, hba3⟩ (fun m4 hpost4 => ?_)
  obtain ⟨hdone4, hbits4⟩ := tfb_done_of_init h hwin_st hprev_st hhead_st hpb_st hsb_st harm hpost4
  refine ⟨fun _ => tfb_post_of_done hinvI hstatus hlvl_or hdone4, fun _ => ?_⟩
  obtain ⟨hpre5, hk5⟩ := tfb_done_of_windup h hwin_st hprev_st hhead_st hwin_pb hprev_pb hhead_pb hsb_st hsb_pb
    hinvI hstatus hlvl_or hpo hdone4 hbits4
  exact ⟨hpre5, fun m5 hpost5 => tfb_post_of_done hinvI hstatus hlvl_or (hk5 m5 hpost5)⟩

end

section
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Trees Zlib.Proof Zlib.Proof.TreesCore
  Zlib.Proof.Math.Trees Zlib.Proof.TreesBuild Zlib.Proof.TreesBitlenSetup
  Zlib.Proof.TreesBuildTreeSetup Zlib.Proof.TreesSend
open Zlib.Proof.TreesFlushBlock
open Zlib.Proof.TreesFlushBlockLazy

/-- Stage (ii) obligation: the `if (s->level > 0) … else …` prologue reaches the join `J0`. -/
def TfbProObl {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) (J0 : TfbJoin) : Prop :=
  ∀ m os dw bufPtr storedLen last,
    TrFlushBlockPreLazy prog gEnv m0 os0 m os [.ptr dw.stBid 0, bufPtr, .int .u64 storedLen, .int .i32 last] →
    vcStmtGen true prog zlibPointerConfig (trFlushBlockSpecEnv h userExt).toContracts gEnv .void
      (kJ (J0 m os dw bufPtr storedLen last))
      { regs := tfbRegs0 dw.stBid bufPtr storedLen last, stack := [], mem := m, os := os } tfbIf0

/-- Stages (iii)-(v) obligation: the three-arm block choice goes from `J0` to `TfbJ3`. -/
def TfbArmObl {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) (J0 : TfbJoin) : Prop :=
  ∀ m os dw bufPtr storedLen last (s : SymState),
    TrFlushBlockPreLazy prog gEnv m0 os0 m os [.ptr dw.stBid 0, bufPtr, .int .u64 storedLen, .int .i32 last] →
    (bufPtr = .null ∨ ∃ pb poff, bufPtr = .ptr pb poff) →
    J0 m os dw bufPtr storedLen last s →
    vcStmtGen true prog zlibPointerConfig (trFlushBlockSpecEnv h userExt).toContracts gEnv .void
      (kJ (TfbJ3 prog gEnv m0 os0 m os dw bufPtr storedLen last)) s tfbIf3

end

end Zlib.Proof.TreesFlushBlockLazy

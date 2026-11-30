import Zlib.Proof.Trees.Flush.Block.LazyPro

/-!
# `_tr_flush_block` under the Lazy invariant: positive-level arm (`Zlib.Proof.TreesFlushBlockLazyArmPos`)

Copies over the Lazy invariant of `TfbPosW` / `TfbStoredPosObl` / `TfbElsePosObl` / `tfb_armPos`
(`TreesFlushBlockArmPos`), `tfb_armDone_ext` (`TreesFlushBlockArmExt`) and `tfb_armPre_pos`
(`TreesFlushBlockArmPre3`).
-/

namespace Zlib.Proof.TreesFlushBlockLazy

section
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Trees Zlib.Proof Zlib.Proof.TreesCore
  Zlib.Proof.TreesBuild Zlib.Proof.TreesBitlenSetup Zlib.Proof.TreesBuildTreeSetup
local macro "vc_steps" : tactic => `(tactic| (
  vc_unfold_to_loop
  try simp only [forall_eq, eq_self, true_and, and_true]
  vc_unfold_to_loop
  try simp only [forall_eq, eq_self, true_and, and_true]
  vc_unfold_to_loop
  try simp only [forall_eq, eq_self, true_and, and_true]
  vc_unfold_to_loop
  try simp only [forall_eq, eq_self, true_and, and_true]))
open Zlib.Proof.TreesFlushBlock
open Zlib.Proof.TreesFlushBlockLazy

/-- The facts of `TfbJ0pos` (without the state equation). -/
def TfbPosW (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (m : Mem) (os : OSState) (dw : DeflateWitness)
    (sb : BlockId) (soff : Int64) (dwI : DeflateWitness) (m1 m2 m3 m4 : Mem) (bv : BV32)
    (litBuf n : Nat) (pblk : Block) (ol sl : BV64) (stg : BV32) (olb : BV64) : Prop :=
  dwI.stBid = dw.stBid ∧ DeflateStateInvLazy prog.tags gEnv m (.ptr sb soff) dwI ∧
    TfbDtEff prog.tags m m1 sb soff ∧ TfbSymFacts prog.tags m1 dwI litBuf n pblk ∧
    BuildTreePost prog m1 os [.ptr dw.stBid 0, .ptr dw.stBid (Int64.ofNat TreeKind.lit.descOff)] .void m2 os ∧
    BuildTreePost prog m2 os [.ptr dw.stBid 0, .ptr dw.stBid (Int64.ofNat TreeKind.dist.descOff)] .void m3 os ∧
    TreesBlTree.BuildBlTreePost prog gEnv m0 os0 m3 os [.ptr dw.stBid 0] (.int .i32 bv) m4 os ∧
    readField? prog.tags m4 (.ptr dw.stBid 0) "internal_state" "opt_len" = some (.int .u64 ol) ∧
    readField? prog.tags m4 (.ptr dw.stBid 0) "internal_state" "static_len" = some (.int .u64 sl) ∧
    readField? prog.tags m4 (.ptr dw.stBid 0) "internal_state" "strategy" = some (.int .i32 stg) ∧
    (olb = tfbLenb sl ∨ olb = tfbLenb ol) ∧
    ((tfbLenb sl).toNat ≤ (tfbLenb ol).toNat ∨ stg.toInt = 4 → olb = tfbLenb sl) ∧
    (¬((tfbLenb sl).toNat ≤ (tfbLenb ol).toNat ∨ stg.toInt = 4) → olb = tfbLenb ol) ∧
    (∃ lvl, readIntField? prog.tags m (.ptr dw.stBid 0) "internal_state" "level" = some lvl ∧ 0 < lvl)

/-- Remaining stage (iii) obligation: the stored arm when `level > 0`. -/
def TfbStoredPosObl {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) : Prop :=
  ∀ m os dw bufPtr storedLen last sb soff dwI m1 m2 m3 m4 bv litBuf n pblk ol sl stg olb (pb : BlockId) (poff : Int64),
    TrFlushBlockPreLazy prog gEnv m0 os0 m os [.ptr dw.stBid 0, bufPtr, .int .u64 storedLen, .int .i32 last] →
    TfbPosW prog gEnv m0 os0 m os dw sb soff dwI m1 m2 m3 m4 bv litBuf n pblk ol sl stg olb →
    bufPtr = .ptr pb poff → (tfbSL4 storedLen).toNat ≤ olb.toNat →
    vcStmtGen true prog zlibPointerConfig (trFlushBlockSpecEnv h userExt).toContracts gEnv .void
      (kJ (TfbJ3 prog gEnv m0 os0 m os dw bufPtr storedLen last))
      { regs := tfbRegsMin dw.stBid bufPtr storedLen last bv olb (tfbLenb sl), stack := [], mem := m4, os := os }
      tfbThen3

/-- Remaining stages (iv)-(v) obligation: the static / dynamic arms when `level > 0`. -/
def TfbElsePosObl {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) : Prop :=
  ∀ m os dw bufPtr storedLen last sb soff dwI m1 m2 m3 m4 bv litBuf n pblk ol sl stg olb,
    TrFlushBlockPreLazy prog gEnv m0 os0 m os [.ptr dw.stBid 0, bufPtr, .int .u64 storedLen, .int .i32 last] →
    TfbPosW prog gEnv m0 os0 m os dw sb soff dwI m1 m2 m3 m4 bv litBuf n pblk ol sl stg olb →
    (bufPtr = .null ∨ ¬ (tfbSL4 storedLen).toNat ≤ olb.toNat) →
    vcStmtGen true prog zlibPointerConfig (trFlushBlockSpecEnv h userExt).toContracts gEnv .void
      (kJ (TfbJ3 prog gEnv m0 os0 m os dw bufPtr storedLen last))
      { regs := tfbRegsMin dw.stBid bufPtr storedLen last bv olb (tfbLenb sl), stack := [], mem := m4, os := os }
      tfbElse3

theorem tfb_armPos {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (hS : TfbStoredPosObl h userExt) (hE : TfbElsePosObl h userExt) :
    TfbArmPosObl h userExt (TfbJ0pos prog gEnv m0 os0) := by
  intro m os dw bufPtr storedLen last s hpre hbt hJ
  rcases hJ with ⟨sb, soff, dwI, m1, m2, m3, m4, bv, litBuf, n, pblk, ol, sl, stg, olb,
    w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, w14, rfl⟩
  exact tfb_if3_split h userExt _ hbt
    (fun pb poff hp hle => hS m os dw bufPtr storedLen last sb soff dwI m1 m2 m3 m4 bv litBuf n pblk ol sl stg olb
      pb poff hpre ⟨w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, w14⟩ hp hle)
    (fun hc => hE m os dw bufPtr storedLen last sb soff dwI m1 m2 m3 m4 bv litBuf n pblk ol sl stg olb
      hpre ⟨w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, w14⟩ hc)

end

section
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Trees Zlib.Proof Zlib.Proof.TreesCore
  Zlib.Proof.TreesBuild
open Zlib.Proof.TreesFlushBlock
open Zlib.Proof.TreesFlushBlockLazy

theorem tfb_armDone_ext {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0)
    {m m4 m' : Mem} {os : OSState} {dw : DeflateWitness} {sb : BlockId} {soff : Int64}
    {pbsz pend pend' : Nat} {biBuf' : BV16} {bv' : Nat}
    (hinv : DeflateStateInvLazy prog.tags gEnv m (.ptr sb soff) dw) (hsb_own : sb ∉ dw.ownedList)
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
  have hown := (DeflateStateInvCoreLazy.owned_heap hinv.1)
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
    obtain ⟨sbk, hsbk⟩ := Option.isSome_iff_exists.mp (DeflateStateInvCoreLazy.strm_blk_some h hinv.1)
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

end

section
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Trees Zlib.Proof Zlib.Proof.TreesCore
  Zlib.Proof.TreesBuild Zlib.Proof.TreesBitlenSetup Zlib.Proof.TreesBuildTreeSetup
open Zlib.Proof.TreesFlushBlock
open Zlib.Proof.TreesFlushBlockLazy

set_option maxHeartbeats 4000000 in
theorem tfb_armPre_pos {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0)
    {m m1 m2 m3 m4 : Mem} {os : OSState} {dw : DeflateWitness} {sb : BlockId} {soff : Int64} {bv : BV32}
    (hinv : DeflateStateInvLazy prog.tags gEnv m (.ptr sb soff) dw) (hsb_own : sb ∉ dw.ownedList)
    (htc : TypedCell prog.tags m (.ptr sb soff) (.structTy "z_stream_s"))
    (heff : TfbDtEff prog.tags m m1 sb soff)
    (hpostL : BuildTreePost prog m1 os [.ptr dw.stBid 0, .ptr dw.stBid (Int64.ofNat TreeKind.lit.descOff)] .void m2 os)
    (hpostD : BuildTreePost prog m2 os [.ptr dw.stBid 0, .ptr dw.stBid (Int64.ofNat TreeKind.dist.descOff)] .void m3 os)
    (hpostBl : TreesBlTree.BuildBlTreePost prog gEnv m0 os0 m3 os [.ptr dw.stBid 0] (.int .i32 bv) m4 os)
    (hshape : TfbBlShape prog.tags m4 dw.stBid) :
    TfbArmPre prog gEnv m0 os0 m os dw sb soff m4 ∧
    (∀ fld, fld ∉ tfbStModNames →
      readField? prog.tags m4 (.ptr dw.stBid 0) "internal_state" fld =
        readField? prog.tags m (.ptr dw.stBid 0) "internal_state" fld) ∧
    (∀ b, b ≠ dw.stBid → b ≠ sb → m4.blocks b = m.blocks b) := by
  obtain ⟨hwin_st, hprev_st, hhead_st, hpb_st, _, _, _, hsb_st, hsb_pb⟩ := tfb_distinct hinv hsb_own
  have hsb_nw : sb ≠ dw.winBid ∧ sb ≠ dw.prevBid ∧ sb ≠ dw.headBid := by
    simp only [DeflateWitness.ownedList, List.mem_cons, List.not_mem_nil, or_false, not_or] at hsb_own
    exact ⟨hsb_own.2.1, hsb_own.2.2.1, hsb_own.2.2.2.1⟩
  obtain ⟨⟨P, hbm1, hP⟩, hstrm1, ⟨dt1, hdt1⟩⟩ := heff
  have hst1 : m1.blocks dw.stBid = m.blocks dw.stBid := hbm1.otherEq _ (fun e => hsb_st e.symm)
  obtain ⟨s0, hs0, hp0, hsz0, hba0, hk0⟩ := tfb_stblk h hinv (rfl : m.blocks dw.stBid = m.blocks dw.stBid)
  have hs1 : m1.blocks dw.stBid = some s0 := hst1.trans hs0
  obtain ⟨hbmL, _, _, hcapL, _⟩ := tfb_btPost_facts hpostL
  obtain ⟨hbmD, _, _, hcapD, _⟩ := tfb_btPost_facts hpostD
  obtain ⟨maxL, hmL2, hmcL⟩ := tfb_btPost_maxCode hpostL
  obtain ⟨maxD, hmD2, hmcD⟩ := tfb_btPost_maxCode hpostD
  dsimp only [TreeKind.elems, TreeKind.descOff, TreeKind.treeCap, TreeKind.treeOff] at hmL2 hmcL hmD2 hmcD hcapL hcapD
  rcases hpostBl with ⟨_, hlib4, stB, maxL', maxD', _, _, _, _, _, _, harg, _, _, _, hrdL, hrdD, _, _, _, _, hbmBl,
    h65L, h65D, _, _, hopt', hstat', _⟩
  injection harg with e1; injection e1 with e1'; subst e1'
  obtain ⟨s2, hs2, hmeta2, _⟩ := hbmL.blkRel s0 hs1
  obtain ⟨s3, hs3, hmeta3, _⟩ := hbmD.blkRel s2 hs2
  have hsz16 : sizeofTy prog.tags (.int .u16) = 2 := by rw [sizeofTy_int]; rfl
  have hsz32 : sizeofTy prog.tags (.int .i32) = 4 := by rw [sizeofTy_int]; rfl
  -- `maxL'`, `maxD'` agree with the `build_tree` max codes, or are huge
  have hmcL3 : Sem.readVal prog.tags m3 dw.stBid (Int64.ofNat 2912) (.int .i32) =
      some (.int .i32 (BitVec.ofInt IntKind.i32.bits maxL)) :=
    (hbmD.readVal_nat_unchanged hs2 (by decide) (fun j hj => by
      rw [hsz32] at hj
      dsimp only [BuildTreeModByte, TreeKind.treeOff, TreeKind.treeCap, TreeKind.elems, TreeKind.descOff]
      omega)).trans hmcL
  have hL' : maxL' < 286 ∨ 1440 ≤ maxL' := by
    have heq := (hrdL.symm.trans hmcL3)
    injection heq with hv; injection hv with _ hbv
    rcases tfb_maxCode_eq (maxC := maxL) (by omega) hbv with h1 | h1 <;> omega
  have hD' : maxD' < 30 ∨ 1440 ≤ maxD' := by
    have heq := (hrdD.symm.trans hmcD)
    injection heq with hv; injection hv with _ hbv
    rcases tfb_maxCode_eq (maxC := maxD) (by omega) hbv with h1 | h1 <;> omega
  have hbmS : BlkMut m1 m4 dw.stBid TfbStMod :=
    ((hbmL.trans hbmD).trans hbmBl).mono (fun i hi => by
      rcases hi with (h1 | h2) | h3
      · exact tfb_btMod_stMod i .lit (Or.inl rfl) h1
      · exact tfb_btMod_stMod i .dist (Or.inr rfl) h2
      · exact tfb_blMod_stMod i hL' hD' h3)
  obtain ⟨s4, hs4, hmeta4, _⟩ := hbmS.blkRel s0 hs1
  have hrvS : ∀ off (ty : CTy), off < 2 ^ 63 → (∀ j < sizeofTy prog.tags ty, ¬ TfbStMod (off + j)) →
      Sem.readVal prog.tags m4 dw.stBid (Int64.ofNat off) ty = Sem.readVal prog.tags m dw.stBid (Int64.ofNat off) ty :=
    fun off ty hlt hd => (hbmS.readVal_nat_unchanged hs1 hlt hd).trans (readVal_eq_of_blocks_eq prog.tags hst1 _ _)
  have hrfS : ∀ fld, fld ∉ tfbStModNames →
      readField? prog.tags m4 (.ptr dw.stBid 0) "internal_state" fld =
        readField? prog.tags m (.ptr dw.stBid 0) "internal_state" fld :=
    fun fld hn => (tfb_stMod_readField h hs1 hbmS hn).trans (readField?_congr_block prog.tags hst1)
  have hsbE : m4.blocks sb = m1.blocks sb := hbmS.otherEq _ hsb_st
  obtain ⟨_, _, sblk, hpeq, hsblk, _, hin, _⟩ := htc
  cases hpeq
  have hsoff := (inBounds_iff.mp hin).1
  have hbmLE := tfb_le_of_blkMut_range (os := os) hbm1 (lo := soff.toInt.toNat) (hi := soff.toInt.toNat + 112)
    (fun i hi => by have := hP i hi; omega) (by simp [hsblk])
  have hrnS : ∀ fld, fld ∉ tfbStModNames →
      readNatField? prog.tags m4 (.ptr dw.stBid 0) "internal_state" fld =
        readNatField? prog.tags m (.ptr dw.stBid 0) "internal_state" fld :=
    fun fld hn => by unfold readNatField?; rw [hrfS fld hn]
  have hriS : ∀ fld, fld ∉ tfbStModNames →
      readIntField? prog.tags m4 (.ptr dw.stBid 0) "internal_state" fld =
        readIntField? prog.tags m (.ptr dw.stBid 0) "internal_state" fld :=
    fun fld hn => by unfold readIntField?; rw [hrfS fld hn]
  have hrnZ : ∀ fld ∈ tfbStrmFields,
      readNatField? prog.tags m4 (.ptr sb soff) "z_stream_s" fld =
        readNatField? prog.tags m (.ptr sb soff) "z_stream_s" fld :=
    fun fld hf => by unfold readNatField?; rw [readField?_congr_block prog.tags hsbE, hstrm1 fld hf]
  have hrvBl : ∀ off (ty : CTy), off < 2 ^ 63 →
      (∀ j < sizeofTy prog.tags ty, ¬ TreesBlTree.BuildBlTreeModByte maxL' maxD' (off + j)) →
      Sem.readVal prog.tags m4 dw.stBid (Int64.ofNat off) ty = Sem.readVal prog.tags m3 dw.stBid (Int64.ofNat off) ty :=
    fun off ty hlt hd => hbmBl.readVal_nat_unchanged hs3 hlt hd
  have hrvD : ∀ off (ty : CTy), off < 2 ^ 63 →
      (∀ j < sizeofTy prog.tags ty, ¬ BuildTreeModByte .dist (off + j)) →
      Sem.readVal prog.tags m3 dw.stBid (Int64.ofNat off) ty = Sem.readVal prog.tags m2 dw.stBid (Int64.ofNat off) ty :=
    fun off ty hlt hd => hbmD.readVal_nat_unchanged hs2 hlt hd
  obtain ⟨⟨blmc, hblmc⟩, ⟨hl, hhl, hl0, hl1⟩, ⟨hm, hhm, hm0, hm1⟩, hbl39, hbl16, hdep⟩ := hshape
  have hc := hinv.1
  rcases hc with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hpbuf, _⟩
  rcases hpbuf with ⟨litBuf, pbufSize, pOutOff, pending, symNext, symEnd, optLen, staticLen, matches_, biBuf,
    biValid, biUsed, pblk, f1, f2, f3, f4, f5, f6, f7, f8, _, _, f11, f12, f13, f14,
    d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, hpblk, hpk, hpp, hpsz, hpal, hby, hsy⟩
  have hopt4 := tfb_readNat_of_readVal h "opt_len" _ .u64 _ fd_opt_len rfl rfl hopt'
  have hstat4 := tfb_readNat_of_readVal h "static_len" _ .u64 _ fd_static_len rfl rfl hstat'
  have hpb4 : m4.blocks dw.pbufBid = m.blocks dw.pbufBid :=
    (hbmS.otherEq _ hpb_st).trans (hbm1.otherEq _ (fun e => hsb_pb e.symm))
  have hfp1 := hbm1.to_framePreserved
  have hspp1 : StackPostPreserved m m1 (fun b => b = sb) := ⟨hbm1.nextLe, fun b blk hb hk => by
    refine ⟨fun hne => (hbm1.otherEq b hne).trans hb, ?_⟩
    by_cases he : b = sb
    · subst he; obtain ⟨s1', hs1', hm', _⟩ := hbm1.blkRel blk hb; exact ⟨s1', hs1', hm'.2.2.2.1.trans hk⟩
    · exact ⟨blk, (hbm1.otherEq b he).trans hb, hk⟩⟩
  refine ⟨⟨hlib4,
    ⟨s0, s4, hs0, hs4, hmeta4, hmeta4.2.2.2.1.trans hk0, hmeta4.2.2.1.trans hp0, by rw [hmeta4.1]; exact hsz0,
      by rw [hmeta4.2.2.2.2]; exact hba0⟩,
    (hbmS.otherEq _ hwin_st).trans (hbm1.otherEq _ (fun e => hsb_nw.1 e.symm)),
    (hbmS.otherEq _ hprev_st).trans (hbm1.otherEq _ (fun e => hsb_nw.2.1 e.symm)),
    (hbmS.otherEq _ hhead_st).trans (hbm1.otherEq _ (fun e => hsb_nw.2.2 e.symm)),
    fun fld hf => (readField?_congr_block prog.tags hsbE).trans (hstrm1 fld hf),
    fun ⟨⟨tin, h1⟩, ⟨tout, h2⟩, ⟨ad, h3⟩, _⟩ =>
      ⟨⟨tin, (hrnZ _ (by simp [tfbStrmFields])).trans h1⟩, ⟨tout, (hrnZ _ (by simp [tfbStrmFields])).trans h2⟩,
        ⟨ad, (hrnZ _ (by simp [tfbStrmFields])).trans h3⟩, ⟨dt1, (readIntField?_congr_block prog.tags hsbE).trans hdt1⟩⟩,
    ⟨fun blk hb => by
        obtain ⟨s1', hs1', hm', _⟩ := hbm1.blkRel blk hb
        exact ⟨s1', hsbE.trans hs1', hm'.1, hm'.2.1, hm'.2.2.1, hm'.2.2.2.1, hm'.2.2.2.2⟩,
      fun blk hb => by
        obtain ⟨s1', hs1', _, hby'⟩ := hbm1.blkRel blk hb
        exact ⟨s1', hsbE.trans hs1', fun i hi => hby' i (fun hp => by have := hP i hp; omega)⟩⟩,
    fun fld hf => hrfS fld (tfb_post_not_stMod fld hf),
    fun fld hf => hrfS fld (tfb_core_not_stMod fld hf),
    fun off hoff el => by
      have hlo : off = 2904 ∨ off = 2920 ∨ off = 2928 ∨ off = 2944 ∨ off = 2952 ∨ off = 2968 := by
        simpa [tfbDescOffs] using hoff
      refine hrvS off _ (by omega) (fun j hj => ?_)
      rw [sizeofTy_ptr] at hj; unfold TfbStMod; omega,
    ⟨⟨_, _, blmc, hl, hm,
      (hrvBl 2912 _ (by decide) (fun j hj => tfb_bl_mc (Or.inl rfl) hL' hD' (by rw [hsz32] at hj; exact hj))).trans hmcL3,
      (hrvBl 2936 _ (by decide) (fun j hj => tfb_bl_mc (Or.inr rfl) hL' hD' (by rw [hsz32] at hj; exact hj))).trans hmcD,
      hblmc, hhl, hhm, hl0, hl1, hm0, hm1⟩,
     fun i hi => by
       obtain ⟨fc, dl, a, b⟩ := hcapL i (by omega)
       have hfc := (hrvBl (212 + 4 * i) (.int .u16) (by omega) (fun j hj =>
         tfb_bl_fc (Or.inl rfl) (by omega) hL' hD' (by rw [hsz16] at hj; exact hj))).trans
         ((hrvD (212 + 4 * i) (.int .u16) (by omega) (fun j hj =>
           tfb_d_lit_fc hi (by rw [hsz16] at hj; exact hj))).trans a)
       by_cases hi' : i = maxL' + 1
       · subst hi'; exact ⟨fc, _, hfc, h65L⟩
       · exact ⟨fc, dl, hfc, (hrvBl (212 + 4 * i + 2) (.int .u16) (by omega) (fun j hj =>
           tfb_bl_dlL hi hi' hD' (by rw [hsz16] at hj; exact hj))).trans
           ((hrvD (212 + 4 * i + 2) (.int .u16) (by omega) (fun j hj =>
             tfb_d_lit_dl hi (by rw [hsz16] at hj; exact hj))).trans b)⟩,
     fun i hi => by
       obtain ⟨fc, dl, a, b⟩ := hcapD i (by omega)
       have hfc := (hrvBl (2504 + 4 * i) (.int .u16) (by omega) (fun j hj =>
         tfb_bl_fc (Or.inr rfl) (by omega) hL' hD' (by rw [hsz16] at hj; exact hj))).trans a
       by_cases hi' : i = maxD' + 1
       · subst hi'; exact ⟨fc, _, hfc, h65D⟩
       · exact ⟨fc, dl, hfc, (hrvBl (2504 + 4 * i + 2) (.int .u16) (by omega) (fun j hj =>
           tfb_bl_dlD hi hi' hL' (by rw [hsz16] at hj; exact hj))).trans b⟩,
     hbl39, hbl16, hdep⟩,
    ⟨litBuf, pbufSize, pOutOff, pending, symNext, symEnd, _, _, matches_, biBuf, biValid, biUsed, pblk,
      (hrnS _ (by decide)).trans f1, (hrnS _ (by decide)).trans f2, (hrfS _ (by decide)).trans f3,
      (hrfS _ (by decide)).trans f4, (hrnS _ (by decide)).trans f5, (hrfS _ (by decide)).trans f6,
      (hrnS _ (by decide)).trans f7, (hrnS _ (by decide)).trans f8, hopt4, hstat4,
      (hrnS _ (by decide)).trans f11, (hrnS _ (by decide)).trans f12, (hriS _ (by decide)).trans f13,
      (hriS _ (by decide)).trans f14,
      d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, hpb4.trans hpblk, hpk, hpp, hpsz, hpal, hby, hsy⟩,
    tfb_fp_trans (S1 := fun b => b = sb ∨ b = dw.stBid ∨ b = dw.pbufBid)
      ⟨fun b hs hn => hfp1.1 b hs (fun e => hn (Or.inl e)), fun b blk hn hs hna => hfp1.2 b blk hn hs (fun e => hna (Or.inl e))⟩
      hbmS.to_framePreserved (fun b hb => Or.inr (Or.inl hb)),
    (hspp1.trans (hbmS.to_stackPostPreserved hs1 hk0)).mono (fun b hb => hb.elim id False.elim),
    tfb_nhl_blkMut (tfb_nhl_blkMut (fun b blk hb _ => Or.inl (by simp [hb])) (by simp [hsblk]) hbm1)
      (by simp [hs0]) hbmS,
    tfb_le_trans_noAlloc hbmLE (hbmS.to_localEffect hs1) (fun _ _ x => x) (fun b i x => absurd x (inMutRanges_nil b i))
      (fun _ x => x) (fun b x => absurd x (touchesBlock_nil b)) (fun _ x => x.elim) (fun b hb => Or.inl hb)⟩,
    hrfS, fun b h1 h2 => (hbmS.otherEq b h1).trans (hbm1.otherEq b h2)⟩

end

end Zlib.Proof.TreesFlushBlockLazy

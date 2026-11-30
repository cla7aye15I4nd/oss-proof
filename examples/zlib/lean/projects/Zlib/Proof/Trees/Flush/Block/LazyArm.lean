import Zlib.Proof.Trees.Flush.Block.LazyTail

/-!
# `_tr_flush_block` under the Lazy invariant: prologue / arm obligations (`Zlib.Proof.TreesFlushBlockLazyArm`)

Copies over the Lazy invariant of `TfbProPosObl` / `tfb_hpro` (`TreesFlushBlockPro`), `tfb_armDone_bs`
(`TreesFlushBlockArmBs`), `tfb_arm_neg` (`TreesFlushBlockStoredNeg`) and `TfbArmPosObl` / `tfb_harm`
(`TreesFlushBlockMain`).
-/

namespace Zlib.Proof.TreesFlushBlockLazy

section
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Trees Zlib.Proof Zlib.Proof.TreesCore
  Zlib.Proof.TreesBuild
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

/-- Remaining stage (ii) obligation: the `level > 0` branch reaches `J0pos`. -/
def TfbProPosObl {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) (J0pos : TfbJoin) : Prop :=
  ∀ m os dw bufPtr storedLen last,
    TrFlushBlockPreLazy prog gEnv m0 os0 m os [.ptr dw.stBid 0, bufPtr, .int .u64 storedLen, .int .i32 last] →
    (∃ lvl, readIntField? prog.tags m (.ptr dw.stBid 0) "internal_state" "level" = some lvl ∧ 0 < lvl) →
    vcStmtGen true prog zlibPointerConfig (trFlushBlockSpecEnv h userExt).toContracts gEnv .void
      (kJ (J0pos m os dw bufPtr storedLen last))
      { regs := tfbRegs0 dw.stBid bufPtr storedLen last, stack := [], mem := m, os := os } tfbThen0

theorem tfb_hpro {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) (J0pos : TfbJoin)
    (hpos : TfbProPosObl h userExt J0pos) : TfbProObl h userExt (TfbJ0 prog J0pos) := by
  intro m os dw bufPtr storedLen last hpre
  have hpre' := hpre
  rcases hpre' with ⟨_, sPtr, bufPtr', storedLen', last', strmPtr, sb', soff', dw', lvl, _, _, _,
    hargs, _, hsp, _, _, _, _, hlvl, _⟩
  subst hsp
  have hst' : dw'.stBid = dw.stBid := tfb_args_head hargs.symm
  rw [hst'] at hlvl
  obtain ⟨hrf, hlo, hhi⟩ := tfb_readField_level h hlvl
  rw [tfbIf0_eq, vcStmtGen_ifStmt_some_mk, vcExprR_binary_mk]
  refine vcExprR_arrow_readField?_schema (x := "s") (b := dw.stBid) (off := 0)
    (pty := .ptr (.typedef "deflate_state" (.structTy "internal_state"))) (internalStateLayoutOK_of_init h)
    rfl (by decide) (by decide) rfl rfl rfl
    (by zlib_schema_field_tac) (by decide) hrf ?_
  vc_steps
  have hti : (BitVec.ofInt IntKind.i32.bits lvl).toInt = lvl := by
    simp only [IntKind.bits, BitVec.toInt_ofInt]; exact Int.bmod_eq_of_le (by omega) (by omega)
  rw [hti]
  refine ⟨fun hc => ?_, fun hc => ?_⟩
  · by_cases hp : lvl > 0
    · exact vcStmtGen_mono (kJ_le _ _ (fun s hs => Or.inr hs))
        (hpos m os dw bufPtr storedLen last hpre ⟨lvl, hlvl, hp⟩)
    · simp [hp] at hc
  · have hle : lvl ≤ 0 := by
      by_cases hp : lvl > 0
      · simp [hp] at hc
      · omega
    exact tfb_else_vc h userExt _ (Or.inl ⟨rfl, lvl, hlvl, hle⟩)

end

section
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Trees Zlib.Proof Zlib.Proof.TreesCore
  Zlib.Proof.TreesBuild
open Zlib.Proof.TreesFlushBlock
open Zlib.Proof.TreesFlushBlockLazy

theorem tfb_armDone_bs {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0)
    {m m' : Mem} {os : OSState} {dw : DeflateWitness} {sb : BlockId} {soff : Int64}
    {pbsz pend pend' : Nat} {biBuf' : BV16} {bv' : Nat}
    (hlib : LibGlobalsOk prog gEnv m0 os0 m os)
    (hinv : DeflateStateInvLazy prog.tags gEnv m (.ptr sb soff) dw) (hsb_own : sb ∉ dw.ownedList)
    (hpo : readField? prog.tags m (.ptr dw.stBid 0) "internal_state" "pending_out" = some (.ptr dw.pbufBid 0))
    (hpbsz : readNatField? prog.tags m (.ptr dw.stBid 0) "internal_state" "pending_buf_size" = some pbsz)
    (hpend : readNatField? prog.tags m (.ptr dw.stBid 0) "internal_state" "pending" = some pend)
    (sh : BitStreamHeap prog.tags m os m' os dw.stBid dw.pbufBid pbsz pend pend' biBuf' bv' tfbBsNames)
    (hbu : ∃ bu, readIntField? prog.tags m' (.ptr dw.stBid 0) "internal_state" "bi_used" = some bu)
    (hcap : 8 * pend' + bv' ≤ 8 * pbsz) :
    TfbArmDone prog gEnv m0 os0 m os dw sb soff m' := by
  have hcomp : StructSchemaComplete prog.tags internalStateSchema :=
    h.base.prog_tags_eq ▸ internalStateSchemaComplete
  obtain ⟨hwin_st, hprev_st, hhead_st, _, hwin_pb, hprev_pb, hhead_pb, hsb_st, hsb_pb⟩ :=
    tfb_distinct hinv hsb_own
  have hcore := hinv.1
  have hown := (DeflateStateInvCoreLazy.owned_heap hcore)
  have hmemb : ∀ x : BlockId, x = dw.winBid ∨ x = dw.prevBid ∨ x = dw.headBid ∨ x = dw.stBid ∨ x = dw.pbufBid →
      x ∈ dw.ownedList := by
    intro x hx; simp only [DeflateWitness.ownedList, List.mem_cons, List.not_mem_nil, or_false]
    rcases hx with rfl | rfl | rfl | rfl | rfl <;> simp
  obtain ⟨s0, hs0, hk0, hp0, hsz0, _⟩ := hcore.2.1
  have hstAt0 := DeflateStateInvCoreLazy.to_structAt_empty h hcore
  have he := sh.eff_blocks_both
  have hother : ∀ b, (m.blocks b).isSome = true → b ≠ dw.stBid → b ≠ dw.pbufBid → m'.blocks b = m.blocks b :=
    fun b hs h1 h2 => he.2.2.1 b hs (fun ht => touchesBlock_nil _ ht)
      (fun hh => by rcases hh with hh | hh; exact h1 hh; exact h2 hh) id
  have hblk_eq : ∀ x, x = dw.winBid ∨ x = dw.prevBid ∨ x = dw.headBid →
      x ≠ dw.stBid → x ≠ dw.pbufBid → m'.blocks x = m.blocks x := by
    intro x hx h1 h2
    obtain ⟨b, hb, _⟩ := hown x (hmemb x (by rcases hx with h | h | h <;> simp [h]))
    exact hother x (by rw [hb]; rfl) h1 h2
  have hsbE : m'.blocks sb = m.blocks sb :=
    hother sb (DeflateStateInvCoreLazy.strm_blk_some h hcore) hsb_st hsb_pb
  have hrv5 : ∀ off ty, 212 ≤ off → off + sizeofTy prog.tags ty ≤ 5900 →
      Sem.readVal prog.tags m' dw.stBid (Int64.ofNat off) ty =
        Sem.readVal prog.tags m dw.stBid (Int64.ofNat off) ty := by
    intro off ty hlo hhi
    refine sh.readVal_st_unchanged_range hs0 (fun i hi => ?_)
    have hoff : (Int64.ofNat off).toInt = (off : Int) := TreesBuild.int64_ofNat_toInt off (by omega)
    rw [hoff, Int.toNat_natCast]
    exact outsideStFields_of_bitStream (fun w hw => hw) (by omega) (by omega)
  have hrf5 : ∀ fld, fld ∉ tfbBsNames →
      readField? prog.tags m' (.ptr dw.stBid 0) "internal_state" fld =
        readField? prog.tags m (.ptr dw.stBid 0) "internal_state" fld :=
    fun fld hn => sh.readField?_unchanged hcomp hs0 hn
  have hrn5 : ∀ fld, fld ∉ tfbBsNames →
      readNatField? prog.tags m' (.ptr dw.stBid 0) "internal_state" fld =
        readNatField? prog.tags m (.ptr dw.stBid 0) "internal_state" fld :=
    fun fld hn => by unfold readNatField?; rw [hrf5 fld hn]
  have hri5 : ∀ fld, fld ∉ tfbBsNames →
      readIntField? prog.tags m' (.ptr dw.stBid 0) "internal_state" fld =
        readIntField? prog.tags m (.ptr dw.stBid 0) "internal_state" fld :=
    fun fld hn => by unfold readIntField?; rw [hrf5 fld hn]
  have hsz16 : sizeofTy prog.tags (.int .u16) = 2 := by rw [sizeofTy_int]; rfl
  have hsz8 : sizeofTy prog.tags (.int .u8) = 1 := by rw [sizeofTy_int]; rfl
  have hsz32 : sizeofTy prog.tags (.int .i32) = 4 := by rw [sizeofTy_int]; rfl
  rcases hcore with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hpbuf, hdesc, hmc, h573, h61, h39, h16, h5308, _, _⟩
  rcases hpbuf with ⟨litBuf, pbufSize, pOutOff, pending, symNext, symEnd, optLen, staticLen, matches_, biBuf,
    biValid, biUsed, pblk, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14,
    d1, d2, d3, d4, d5, d6, d7, d8, _, _, _, _, hpblk, hpk, hpp, hpsz, hpal, hby, hsy⟩
  have hpbE : pbufSize = pbsz := Option.some.inj (f2.symm.trans hpbsz)
  subst pbsz
  have hpdE : pending = pend := Option.some.inj (f5.symm.trans hpend)
  subst pend
  have hpOut0 : pOutOff = 0 := by
    have e := f4.symm.trans hpo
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
  refine ⟨sh.libGlobalsOk hlib,
    ⟨s0, s5, hs0, hs5, ⟨b1, b2, b3, b4, b5⟩, b4.trans hk0, b3.trans hp0, by rw [b1]; exact hsz0,
      tfb_base8 sh.sAt s5 hs5⟩,
    hblk_eq _ (Or.inl rfl) hwin_st hwin_pb, hblk_eq _ (Or.inr (Or.inl rfl)) hprev_st hprev_pb,
    hblk_eq _ (Or.inr (Or.inr rfl)) hhead_st hhead_pb,
    fun fld _ => readField?_congr_block prog.tags hsbE,
    fun ha => ha.congr_block hsbE,
    PreservesOutsideRange.of_blocks_eq hsbE,
    fun fld hf => hrf5 fld (tfb_post_not_bs fld hf),
    fun fld hf => hrf5 fld (tfb_core_not_bs fld hf),
    fun off hoff el => by
      have hlo : 2904 ≤ off ∧ off ≤ 2968 := by
        simp only [tfbDescOffs, List.mem_cons, List.not_mem_nil, or_false] at hoff
        rcases hoff with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      exact hrv5 off _ (by omega) (by rw [sizeofTy_ptr]; omega),
    ?_, ?_, ?_,
    sh.framePreserved (fun b hb => hb.elim (fun e => Or.inr (Or.inl e)) (fun e => Or.inr (Or.inr e.2))),
    StackPostPreserved.mono (fun _ hf => hf.elim)
      (sh.stackPostPreserved ⟨s0, hs0, hk0⟩ (let ⟨pb, hpb, hpk', _⟩ := hown _ (hmemb _ (by simp)); ⟨pb, hpb, hpk'⟩)),
    sh.noHeapLeak,
    LocalEffect.mono (fun b i x => absurd x (inMutRanges_nil b i)) (fun b x => absurd x (touchesBlock_nil b))
      (fun _ x => x) (fun _ x => x) he⟩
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

end

section
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Trees Zlib.Proof Zlib.Proof.TreesCore
  Zlib.Proof.TreesBuild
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

theorem tfb_arm_neg {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) :
    ∀ m os dw bufPtr storedLen last,
      TrFlushBlockPreLazy prog gEnv m0 os0 m os [.ptr dw.stBid 0, bufPtr, .int .u64 storedLen, .int .i32 last] →
      (∃ lvl, readIntField? prog.tags m (.ptr dw.stBid 0) "internal_state" "level" = some lvl ∧ lvl ≤ 0) →
      vcStmtGen true prog zlibPointerConfig (trFlushBlockSpecEnv h userExt).toContracts gEnv .void
        (kJ (TfbJ3 prog gEnv m0 os0 m os dw bufPtr storedLen last))
        { regs := tfbRegsNeg dw.stBid bufPtr storedLen last, stack := [], mem := m, os := os } tfbIf3 := by
  intro m os dw bufPtr storedLen last hpre ⟨lv, hlv, hlv0⟩
  rcases hpre with ⟨hlib, sPtr, bufPtr', storedLen', last', strmPtr, sb, soff, dw', lvl, pend, bv, pbsz,
    hargs, hlast, hsp, hstrm, hinv, _, _, hlvl, _, hsb_own, hpo, hpend, hbv, hpbsz, _, hlvl0, _, hbuf⟩
  subst hsp hstrm
  injection hargs with e1 t1; injection e1 with e1'
  injection t1 with e2 t2; subst e2
  injection t2 with e3 t3; injection e3 with _ e3'; subst e3'
  injection t3 with e4 _; injection e4 with _ e4'; subst e4'
  have hdwE : dw'.stBid = dw.stBid := e1'.symm
  have hlvE : lv = lvl := Option.some.inj (hlv.symm.trans (hdwE ▸ hlvl))
  subst hlvE
  obtain ⟨_, ⟨bb, bo, rfl⟩, hroom⟩ := hlvl0 hlv0
  obtain ⟨biBuf, pblk, hne, hstAt, hpb_rv, hpend_rv, hbb_rv, hbv_rv, hpblk, hprw, hpsz, hple, hbv16,
    hpbszlt⟩ := deflateCore_bitStream_setup h hinv.1 hpend hbv hpbsz
  have hsl5 : storedLen.toNat + 5 < 2 ^ 64 := by omega
  rw [← hdwE, tfbIf3_eq]
  dsimp only [tfbRegsNeg, tfbParamRegs]
  vc_steps
  have hcmp : (if decide (((storedLen + BitVec.ofInt IntKind.u64.bits (BitVec.ofInt IntKind.i32.bits 4).toInt).toNat : Int) ≤
      ((tfbVNeg storedLen).toNat : Int)) = true then (1 : BitVec 32) else 0) ≠ 0 := by
    have hle : (((storedLen + BitVec.ofInt IntKind.u64.bits (BitVec.ofInt IntKind.i32.bits 4).toInt).toNat : Nat) : Int) ≤
        (((tfbVNeg storedLen).toNat : Nat) : Int) := by exact_mod_cast tfb_cmp_neg hsl5
    simp only [hle, decide_true, ↓reduceIte]; decide
  refine ⟨fun _ => ⟨fun _ => ⟨fun _ => ?_, fun hh => absurd (by decide) hh⟩, fun hh => absurd (by decide) hh⟩,
    fun hh => absurd hcmp hh⟩
  let fst := trStoredBlockRawSpec h userExt
  rw [tfbThen3_eq, vcStmtGen_block_cons_mk, vcStmtListGen_singleton_mk, vcStmtGen_expr_mk,
    vcExprDiscard_call_mk, vcExprR_call_mk]
  refine vcExprR_var_fnProto h.base rfl rfl (by decide) (by decide) h.prog_fnProtos__tr_stored_block ?_
  dsimp only [CTy.unqual]; rw [tfb_ctr_stored h userExt]; dsimp only [CallSpec.toCallContract]
  refine ⟨fst.sym_eq.symm, fst.retTy_eq.symm, by rw [fst.paramTys_eq], fst.variadic_eq.symm, ?_⟩
  vc_steps
  rw [vcVarCont_some]
  refine ⟨by decide, List.not_mem_nil, Val.noConfusion, ?_⟩
  vc_steps
  have hco : Sem.coerceCallArgs m fst.spec.paramTys fst.spec.variadic
      [(Val.ptr dw'.stBid 0, (CTy.typedef "deflate_state" (CTy.structTy "internal_state")).ptr),
        (Val.ptr bb bo, (CTy.typedef "charf" (CTy.int IntKind.i8)).ptr),
        (Val.int IntKind.u64 storedLen, CTy.int IntKind.u64), (Val.int IntKind.i32 last, CTy.int IntKind.i32)] =
      some [.ptr dw'.stBid 0, .ptr bb bo, .int .u64 storedLen, .int .i32 last] := by
    rw [fst.paramTys_eq, fst.variadic_eq]
    simp [treesTU_fn__tr_stored_block, Sem.coerceCallArgs, Sem.castVal, CTy.unqual, CTy.isVoid,
      CTy.intKind?, Sem.ofIntCast, IntKind.signed]
    exact ⟨congrArg _ (BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt storedLen.isLt)),
      congrArg _ BitVec.ofInt_toInt⟩
  rw [hco]; dsimp only; rw [fst.pre_eq]
  refine ⟨⟨dw'.stBid, dw'.pbufBid, .ptr bb bo, storedLen, last, pbsz, pend, biBuf, bv, rfl, hlast, hne, hstAt,
    hpb_rv, hpend_rv, hbb_rv, hbv_rv, ⟨pblk, hpblk, hprw, hpsz⟩, hroom, hbv16, hpbszlt,
    hbuf.elim Or.inl (fun h2 => h2.elim (fun hn => absurd hn (by simp))
      (fun ⟨hr, hd⟩ => Or.inr ⟨hr, fun b hp hb => hd b hp (hb.imp id Or.inl)⟩))⟩, ?_⟩
  intro rv m' os' hpost
  rw [fst.post_eq] at hpost
  rcases hpost with ⟨_, hos, st', pb', _, sl', _, pbsz', pend', _, bv', harg, hpend_rv', _, hbv_rv', _, hbu, sh⟩
  subst hos
  injection harg with hp1 t1; injection hp1 with hst' _; subst hst'
  injection t1 with _ t2; injection t2 with hsl _; injection hsl with _ hsl'; subst hsl'
  have hpend_eq : pend' = pend := by
    have heq := hpend_rv'.symm.trans hpend_rv; injection heq with hv; injection hv with _ hbv_eq
    have h1 := congrArg BitVec.toNat hbv_eq
    have hlt1 : pend' < 2 ^ 64 := by have := sh.pendMono; have := sh.pendLe; have := sh.pbszLt; omega
    have hlt2 : pend < 2 ^ 64 := by omega
    simp only [IntKind.bits, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at h1
    exact h1
  subst pend'
  have hbv_eq : bv' = bv := by
    have heq := hbv_rv'.symm.trans hbv_rv; injection heq with hv; injection hv with _ hbv_eq
    have h1 := congrArg BitVec.toInt hbv_eq
    have := sh.bvLe
    simp only [IntKind.bits, BitVec.toInt_ofInt] at h1
    rw [Int.bmod_eq_of_le (by omega) (by omega), Int.bmod_eq_of_le (by omega) (by omega)] at h1
    omega
  subst bv'
  obtain ⟨s4, hs4⟩ := hstAt.blk_some
  have hpbuf_eq : pb' = dw'.pbufBid := by
    have hpb2' := sh.sAt.readField fd_pending_buf (by vc_field_vals_tac)
    have hpb_init : Sem.readVal prog.tags m dw'.stBid 16 (.ptr (.typedef "Bytef" (.typedef "Byte" (.int .u8)))) =
        some (.ptr pb' 0) := by
      have := sh.readVal_st_unchanged_range hs4 (off := 16) (ty := .ptr (.typedef "Bytef" (.typedef "Byte" (.int .u8))))
        (fun i hi => outsideStFields_of_bitStream
          (fun w hw => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hw ⊢; rcases hw with rfl | rfl | rfl | rfl <;> simp)
          (by rw [show (16 : Int64).toInt = 16 from rfl]; rw [sizeofTy_ptr] at hi; omega)
          (by rw [show (16 : Int64).toInt = 16 from rfl]; rw [sizeofTy_ptr] at hi; omega))
      rw [← this]; simpa using hpb2'
    have heq := hpb_init.symm.trans hpb_rv; injection heq with hptr; exact (Val.ptr.inj hptr).1
  subst hpbuf_eq
  have sh' := sh.with_pbsz hpblk hroom hpsz hpbszlt
  dsimp only [kJ, TfbJ3]
  refine ⟨rfl, rfl, ⟨_, _, _, by rw [← hdwE]; rfl⟩, sb, soff, dw', hdwE, hinv,
    tfb_armDone_bs h hlib hinv hsb_own hpo hpbsz hpend sh' hbu (by omega)⟩

end

section
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Trees Zlib.Proof
open Zlib.Proof.TreesFlushBlock
open Zlib.Proof.TreesFlushBlockLazy

/-- Remaining stages (iii)-(v) for `level > 0`: the arm choice from the caller's join `J0pos`. -/
def TfbArmPosObl {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) (J0pos : TfbJoin) : Prop :=
  ∀ m os dw bufPtr storedLen last (s : SymState),
    TrFlushBlockPreLazy prog gEnv m0 os0 m os [.ptr dw.stBid 0, bufPtr, .int .u64 storedLen, .int .i32 last] →
    (bufPtr = .null ∨ ∃ pb poff, bufPtr = .ptr pb poff) →
    J0pos m os dw bufPtr storedLen last s →
    vcStmtGen true prog zlibPointerConfig (trFlushBlockSpecEnv h userExt).toContracts gEnv .void
      (kJ (TfbJ3 prog gEnv m0 os0 m os dw bufPtr storedLen last)) s tfbIf3

theorem tfb_harm {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) (J0pos : TfbJoin)
    (harmPos : TfbArmPosObl h userExt J0pos) : TfbArmObl h userExt (TfbJ0 prog J0pos) := by
  intro m os dw bufPtr storedLen last s hpre hbt hJ
  rcases hJ with ⟨rfl, hneg⟩ | hpos
  · exact tfb_arm_neg h userExt m os dw bufPtr storedLen last hpre hneg
  · exact harmPos m os dw bufPtr storedLen last s hpre hbt hpos

end

end Zlib.Proof.TreesFlushBlockLazy

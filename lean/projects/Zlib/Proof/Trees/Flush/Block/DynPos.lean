import Zlib.Proof.Trees.Flush.Block.Dyn2

/-!
# `_tr_flush_block`, `level > 0`: the dynamic arm from its callee obligations (`Zlib.Proof.TreesFlushBlockDynPos`)
-/

namespace Zlib.Proof.TreesFlushBlock

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Trees Zlib.Proof Zlib.Proof.TreesCore
  Zlib.Proof.TreesBuild Zlib.Proof.TreesSend Zlib.Proof.TreesCompress Zlib.Proof.Math.Trees

/-- **Open obligation (dynamic arm, semantic part).** After the 3-bit `DYN_TREES` header (`sh1`),
`send_all_trees(s, l_desc.max_code + 1, d_desc.max_code + 1, max_blindex + 1)` and
`compress_block(s, dyn_ltree, dyn_dtree)` have their frozen preconditions, and the composed
bit stream fits. The VC plumbing (`tfb_dyn_send`, `tfb_sat_call`, `tfb_dyn_call`,
`tfb_armDone_ext`) is proved in `tfb_dynPos`. Discharge with `TreesNearOpt.dynCodeLens_of_buildTree`,
`dyn_compress_total_fit`, `dyn_compress_prefix_safe'` (and `HdrSmallObl` for `litBuf < 384`). -/
def TfbDynSemObl {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (_h : InitLibzAllProps prog gEnv m0 os0) : Prop :=
  ∀ m os (dw : DeflateWitness) bufPtr storedLen last sb soff (dwI : DeflateWitness) m1 m2 m3 m4 bv litBuf n pblk
    ol sl stg olb (pbsz bv0 : Nat) (m5 : Mem) (biBuf5 : BV16),
    TrFlushBlockPre prog gEnv m0 os0 m os [.ptr dw.stBid 0, bufPtr, .int .u64 storedLen, .int .i32 last] →
    TfbPosW prog gEnv m0 os0 m os dw sb soff dwI m1 m2 m3 m4 bv litBuf n pblk ol sl stg olb →
    (bufPtr = .null ∨ ¬ (tfbSL4 storedLen).toNat ≤ olb.toNat) → tfbLenb sl ≠ olb →
    readNatField? prog.tags m (.ptr dwI.stBid 0) "internal_state" "pending_buf_size" = some pbsz →
    readNatField? prog.tags m (.ptr dwI.stBid 0) "internal_state" "bi_valid" = some bv0 →
    BitStreamHeap prog.tags m4 os m5 os dwI.stBid dwI.pbufBid pbsz 0
      (if 16 - 3 < bv0 then 0 + 2 else 0) biBuf5 (if 16 - 3 < bv0 then bv0 + 3 - 16 else bv0 + 3)
      ["bi_valid", "bi_buf", "pending"] →
    ∃ (maxL maxD mbi : Nat) (sblk : Block),
      bv = BitVec.ofInt IntKind.i32.bits (mbi : Int) ∧ m5.blocks dwI.stBid = some sblk ∧
      Sem.readVal prog.tags m5 dwI.stBid (Int64.ofNat 2912) (.int .i32) =
        some (.int .i32 (BitVec.ofInt IntKind.i32.bits (maxL : Int))) ∧
      Sem.readVal prog.tags m5 dwI.stBid (Int64.ofNat 2936) (.int .i32) =
        some (.int .i32 (BitVec.ofInt IntKind.i32.bits (maxD : Int))) ∧
      maxL < 2 ^ 30 ∧ maxD < 2 ^ 30 ∧ mbi < 2 ^ 30 ∧
      SendAllTreesPre prog gEnv m0 os0 m5 os
        [.ptr dwI.stBid 0, .int .i32 (BitVec.ofInt IntKind.i32.bits ((maxL : Int) + 1)),
          .int .i32 (BitVec.ofInt IntKind.i32.bits ((maxD : Int) + 1)),
          .int .i32 (BitVec.ofInt IntKind.i32.bits ((mbi : Int) + 1))] ∧
      ∀ m6, SendAllTreesPost prog gEnv m0 os0 m5 os
        [.ptr dwI.stBid 0, .int .i32 (BitVec.ofInt IntKind.i32.bits ((maxL : Int) + 1)),
          .int .i32 (BitVec.ofInt IntKind.i32.bits ((maxD : Int) + 1)),
          .int .i32 (BitVec.ofInt IntKind.i32.bits ((mbi : Int) + 1))] .void m6 os →
      ∃ sblk6, m6.blocks dwI.stBid = some sblk6 ∧
        CompressBlockPre prog gEnv m0 os0 m6 os
          [.ptr dwI.stBid 0, .ptr dwI.stBid (Int64.ofNat 212), .ptr dwI.stBid (Int64.ofNat 2504)] ∧
        ∀ m7, CompressBlockPost prog gEnv m0 os0 m6 os
          [.ptr dwI.stBid 0, .ptr dwI.stBid (Int64.ofNat 212), .ptr dwI.stBid (Int64.ofNat 2504)] .void m7 os →
        ∃ (pend' : Nat) (biBuf' : BV16) (bv' : Nat),
          BitStreamHeap prog.tags m4 os m7 os dwI.stBid dwI.pbufBid pbsz 0 pend' biBuf' bv' tfbBsNames ∧
          (∃ bu, readIntField? prog.tags m7 (.ptr dwI.stBid 0) "internal_state" "bi_used" = some bu) ∧
          8 * pend' + bv' ≤ 8 * pbsz

set_option maxHeartbeats 4000000 in
/-- The dynamic arm for `level > 0`, from `TfbDynSemObl`. -/
theorem tfb_dynPos {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (hSem : TfbDynSemObl h) : TfbDynPosObl h userExt := by
  intro m os dw bufPtr storedLen last sb soff dwI m1 m2 m3 m4 bv litBuf n pblk ol sl stg olb hpre hW hc hneq
  have hpre0 := hpre
  have hW0 := hW
  have hshape := tfb_blShape_of_posW h hW
  obtain ⟨hst, hinv, heff, _, hpostL, hpostD, hpostBl, _, _, _, _, _, _, hlvP⟩ := hW
  rcases hpre with ⟨_, sPtr, bufPtr', storedLen', last', strmPtr, sb', soff', dw', lvl, pend, bv0, pbsz,
    hargs, hlast, hsp, hstrm, hinv', htc, _, hlvl, _, hsb_own, hpo, hpend, hbv, hpbsz, _, _, hlvlpos, _⟩
  subst hsp hstrm
  injection hargs with e1 t1; injection e1 with e1'
  injection t1 with e2 t2; subst e2
  injection t2 with e3 t3; injection e3 with _ e3'; subst e3'
  injection t3 with e4 _; injection e4 with _ e4'; subst e4'
  have hst' : dw'.stBid = dwI.stBid := e1'.symm.trans hst.symm
  obtain ⟨es, ed⟩ := tfb_inv_unique hinv' hinv hst'
  subst ed
  injection es with es1 es2; subst es1 es2
  rw [← hst] at hpostL hpostD hpostBl hshape hlvP
  obtain ⟨lv, hlv, hlvpos⟩ := hlvP
  have hlvE : lvl = lv := Option.some.inj (hlvl.symm.trans hlv)
  subst hlvE
  have hp0 : pend = 0 := hlvlpos hlvpos
  subst hp0
  obtain ⟨_, _, _, _, _, _, _, hsb_st, hsb_pb⟩ := tfb_distinct hinv' hsb_own
  have heff' := heff
  obtain ⟨⟨_, hbm1, _⟩, _⟩ := heff'
  have hst1 : m1.blocks dw'.stBid = m.blocks dw'.stBid := hbm1.otherEq _ (fun e => hsb_st e.symm)
  obtain ⟨litB, nB, pblkB, hsymB, hpbB, hlbR, hsnR⟩ := tfb_symFacts hinv' hst1
  obtain ⟨hlb1, _, _, _, _⟩ := hsymB
  obtain ⟨harm, hrfS, hoth⟩ := tfb_armPre_pos h hinv' hsb_own htc heff hpostL hpostD hpostBl hshape
  have harm' := harm
  rcases harm' with ⟨_, ⟨s0, s4, hs0, hs4, hmeta4, _, hp4, _, _⟩, _, _, _, _, _, _, _, _, _, _, hpbuf4, _⟩
  rcases hpbuf4 with ⟨lb4, pbsz4, pOut4, pend4, symN4, _, _, _, _, biBuf4, biValid4, _, pblk4,
    f1, f2, f3, _, f5, _, f7, _, _, _, _, f12, _, f14,
    _, _, d3, _, _, _, _, _, _, _, _, _, hpblk4, _, hpp4, hpsz4, _, _, _⟩
  have hrn : ∀ fld, fld ∉ tfbStModNames →
      readNatField? prog.tags m4 (.ptr dw'.stBid 0) "internal_state" fld =
        readNatField? prog.tags m (.ptr dw'.stBid 0) "internal_state" fld :=
    fun fld hn => by unfold readNatField?; rw [hrfS fld hn]
  have hlbE : lb4 = litB := Option.some.inj (f1.symm.trans ((hrn _ (by decide)).trans hlbR))
  subst lb4
  have hpendE : pend4 = 0 := Option.some.inj (f5.symm.trans ((hrn _ (by decide)).trans hpend))
  subst pend4
  have hpbszE : pbsz4 = pbsz := Option.some.inj (f2.symm.trans ((hrn _ (by decide)).trans hpbsz))
  have d3' : pbsz = 4 * litB := by rw [← hpbszE]; exact d3
  subst pbsz4
  have hsnE : symN4 = 3 * nB := Option.some.inj (f7.symm.trans ((hrn _ (by decide)).trans hsnR))
  subst symN4
  have hpbE : m4.blocks dw'.pbufBid = m.blocks dw'.pbufBid := by
    have hne0 := DeflateStateInvCore.stBid_ne_pbufBid hinv'.1
    exact hoth _ (fun e => hne0 e.symm) (fun e => hsb_pb e.symm)
  have hpbk : pblk4 = pblkB := Option.some.inj (hpblk4.symm.trans (hpbE.trans hpbB))
  subst hpbk
  have hok := internalStateLayoutOK_of_init h
  have hpbsz4 := (hrn _ (by decide)).trans hpbsz
  have hpend4 := (hrn _ (by decide)).trans hpend
  have hbv4 := (hrn _ (by decide)).trans hbv
  obtain ⟨_, _, hne, hstAt0, _, _, _, _, _, _, _, _, hbv16, _⟩ :=
    deflateCore_bitStream_setup h hinv'.1 hpend hbv hpbsz
  have hstAt4 : StructAt prog.tags m4 dw'.stBid 0 internalStateSchema true FieldVals.empty := by
    obtain ⟨b0, hb0, _, hib0, hal0⟩ := hstAt0.cell
    rw [hs0] at hb0; cases hb0
    obtain ⟨e1, _, _, _, e5⟩ := hmeta4
    refine ⟨hstAt0.layoutOK, ⟨s4, hs4, fun _ => hp4, ?_, ?_⟩, fun _ _ _ hv => by simp at hv⟩
    · unfold Mem.inBounds at hib0 ⊢; rw [e1]; exact hib0
    · unfold Mem.isAligned at hal0 ⊢; rw [e5]; exact hal0
  have hpb_rv : Sem.readVal prog.tags m4 dw'.stBid 16 (.ptr (.typedef "Bytef" (.typedef "Byte" (.int .u8)))) =
      some (.ptr dw'.pbufBid 0) := by
    have := readVal_of_readField?_schema hok rfl fd_pending_buf f3
    simpa [bv_toInt_zero] using this
  have hpend_rv : Sem.readVal prog.tags m4 dw'.stBid 40 (.typedef "ulg" (.int .u64)) =
      some (.int .u64 (BitVec.ofNat IntKind.u64.bits 0)) := by
    have ⟨_, hrv⟩ := readVal_u64_of_readNatField?_schema hok rfl fd_pending rfl hpend4
    simpa [bv_toInt_zero] using hrv
  have ⟨_, hbb_rv⟩ := readVal_u16_of_readNatField?_schema hok rfl fd_bi_buf rfl f12
  have ⟨_, hbv_rv⟩ := readVal_i32_of_readNatField?_schema hok rfl fd_bi_valid rfl hbv4
  have sh0 := BitStreamHeap.init (os := os) (pbsz := pbsz) hne hstAt4 hpb_rv hpend_rv (by simpa [bv_toInt_zero] using hbb_rv)
    (by simpa [bv_toInt_zero] using hbv_rv) ⟨pblk4, hpblk4, hpp4, by omega⟩ (by omega) hbv16
  rw [← hst]
  refine tfb_dyn_send h userExt _ hlast sh0 (fun _ => by omega) (fun m5 biBuf5 sh1 => ?_)
  obtain ⟨maxL, maxD, mbi, sblk, hbvx, hsb5, hmL, hmD, hL, hD, hB, hpreS, hkS⟩ :=
    hSem m os dw bufPtr storedLen last _ _ _ m1 m2 m3 m4 bv litBuf n pblk ol sl stg olb pbsz bv0 m5 biBuf5
      hpre0 hW0 hc hneq hpbsz hbv sh1
  refine tfb_sat_call h userExt _ hbvx hsb5 hmL hmD hL hD hB hpreS (fun m6 hpostS => ?_)
  obtain ⟨sblk6, hsb6, hpreC, hkC⟩ := hkS m6 hpostS
  refine ⟨rfl, rfl, tfb_dyn_call h userExt _ hsb6 hpreC (fun m7 hpostC => ?_)⟩
  obtain ⟨pend', biBuf', bv', sh, hbu, hcap⟩ := hkC m7 hpostC
  show TfbJ3 prog gEnv m0 os0 m os dw bufPtr storedLen last (SymState.exitBlock _ 7 0)
  rw [tfb_exit7 rfl]
  exact ⟨rfl, rfl, ⟨_, _, _, by rw [hst]; rfl⟩, _, _, dw', hst, hinv',
    tfb_armDone_ext h hinv' hsb_own hpo harm hpbsz4 hpend4 sh hbu hcap⟩

end Zlib.Proof.TreesFlushBlock

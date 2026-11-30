import Zlib.Proof.Trees.Flush.Block.StaticCB

/-!
# `_tr_flush_block`, `level > 0`: the static arm (`Zlib.Proof.TreesFlushBlockStaticPos`)
-/

namespace Zlib.Proof.TreesFlushBlock

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Trees Zlib.Proof Zlib.Proof.TreesCore
  Zlib.Proof.TreesBuild Zlib.Proof.TreesSend Zlib.Proof.TreesCompress Zlib.Proof.Math.Trees

theorem tfb_exit7 {r : RegEnv} {m : Mem} {os : OSState} (hr : r.length = 7) :
    ({ regs := r, stack := [], mem := m, os := os } : SymState).exitBlock 7 0 =
      { regs := r, stack := [], mem := m, os := os } := by
  rw [symState_exitBlock_mk]; simp [hr]

set_option maxHeartbeats 4000000 in
/-- The static arm (`static_lenb == opt_lenb`) for `level > 0`. -/
theorem tfb_staticPos {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) :
    ∀ m os dw bufPtr storedLen last sb soff dwI m1 m2 m3 m4 bv litBuf n pblk ol sl stg olb,
    TrFlushBlockPre prog gEnv m0 os0 m os [.ptr dw.stBid 0, bufPtr, .int .u64 storedLen, .int .i32 last] →
    TfbPosW prog gEnv m0 os0 m os dw sb soff dwI m1 m2 m3 m4 bv litBuf n pblk ol sl stg olb →
    vcStmtGen true prog zlibPointerConfig (trFlushBlockSpecEnv h userExt).toContracts gEnv .void
      (kJ (TfbJ3 prog gEnv m0 os0 m os dw bufPtr storedLen last))
      { regs := tfbRegsMin dw.stBid bufPtr storedLen last bv olb (tfbLenb sl), stack := [], mem := m4, os := os }
      tfbStat4 := by
  intro m os dw bufPtr storedLen last sb soff dwI m1 m2 m3 m4 bv litBuf n pblk ol sl stg olb hpre hW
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
  obtain ⟨hlb1, hlb2, hnB, hdistB, _⟩ := hsymB
  obtain ⟨harm, hrfS, hoth⟩ := tfb_armPre_pos h hinv' hsb_own htc heff hpostL hpostD hpostBl hshape
  have harm' := harm
  rcases harm' with ⟨hlib4, ⟨s0, s4, hs0, hs4, hmeta4, _, hp4, _, _⟩, _, _, _, _, _, _, _, _, _, _, hpbuf4, _⟩
  rcases hpbuf4 with ⟨lb4, pbsz4, pOut4, pend4, symN4, _, _, _, _, biBuf4, biValid4, _, pblk4,
    f1, f2, f3, _, f5, f6, f7, _, _, _, _, f12, _, f14,
    _, _, d3, _, _, _, _, _, _, _, _, _, hpblk4, _, hpp4, hpsz4, _, _, hby4⟩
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
  refine tfb_static_send h userExt _ hlast sh0 (fun _ => by omega) (fun m5 biBuf5 sh1 => ?_)
  have har : 8 * (if 16 - 3 < bv0 then 0 + 2 else 0) + (if 16 - 3 < bv0 then bv0 + 3 - 16 else bv0 + 3) = bv0 + 3 ∧
      (if 16 - 3 < bv0 then 0 + 2 else 0) ≤ 2 ∧ (if 16 - 3 < bv0 then bv0 + 3 - 16 else bv0 + 3) ≤ 16 := by
    by_cases hc : 16 - 3 < bv0 <;> simp only [hc, ↓reduceIte] <;> omega
  refine tfb_static_cb h userExt _ sh1 hlib4 hs4 hp4 hpbsz4 f6 f1 ((hrn _ (by decide)).trans hsnR) hpblk4 hpp4
    hby4 hdistB hlb1 hlb2 hnB d3' har.1 hbv16 har.2.1 har.2.2 ⟨_, f14⟩ (fun m6 pend' biBuf' bv' sh hbu hcap => ?_)
  show TfbJ3 prog gEnv m0 os0 m os dw bufPtr storedLen last (SymState.exitBlock _ 7 0)
  rw [tfb_exit7 rfl]
  exact ⟨rfl, rfl, ⟨_, _, _, by rw [hst]; rfl⟩, _, _, dw', hst, hinv',
    tfb_armDone_ext h hinv' hsb_own hpo harm hpbsz4 hpend4 sh hbu hcap⟩

end Zlib.Proof.TreesFlushBlock

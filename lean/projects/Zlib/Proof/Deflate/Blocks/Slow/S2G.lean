import Zlib.Proof.Deflate.Blocks.Slow.S2G1
import Zlib.Proof.Deflate.Blocks.Slow.S2St
import Zlib.Proof.Deflate.Blocks.Slow.S2D

/-!
# `deflate_slow` prev-match arm: the memory-level obligation (`Zlib.Proof.DeflateBlocksSlowS2G`)

`dbS2_prevMem2_holds : dbS2_PrevMemObl2` — the state at the arm's exit memory `m12` (`dbS2_PrevEmit`), from
the arm's statement-level facts and the insert loop's exit hash state `dbS2_LoopHead`.
-/

namespace Zlib.Proof

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate
open Zlib.Proof.TreesCore Zlib.Proof.TreesBuild Zlib.Proof.TreesTallyDetect

private theorem dbS2_rf_u32 {a b : Nat} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) {x : Option Val}
    (h1 : x = some (.int .u32 (BitVec.ofNat 32 a))) (h2 : x = some (.int .u32 (BitVec.ofNat 32 b))) : a = b := by
  rw [h1] at h2
  have h3 := congrArg BitVec.toNat (eq_of_heq (Val.int.inj (Option.some.inj h2)).2)
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at h3
  exact h3

private theorem dbS2_rv_of_nat {tags : TypeEnv} {m : Mem} {b : BlockId} (hok : StructLayoutOK tags internalStateSchema)
    {fld : String} {off n : Nat} (hf : internalStateSchema.field? fld = some ⟨fld, off, .typedef "uInt" (.int .u32), 4, 4⟩)
    (hrn : readNatField? tags m (.ptr b 0) "internal_state" fld = some n) :
    n < 2 ^ 32 ∧ Sem.readVal tags m b (Int64.ofNat off) (.int .u32) = some (.int .u32 (BitVec.ofNat 32 n)) := by
  obtain ⟨h1, h2⟩ := readVal_u32_of_readNatField?_schema hok rfl hf rfl hrn
  refine ⟨h1, ?_⟩
  simpa [Sem.readVal, CTy.unqual, TreesBuild.int64_ofInt_natCast_b] using h2

set_option maxHeartbeats 16000000 in
theorem dbS2_prevMem2_holds {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) : dbS2_PrevMemObl2 prog gEnv m0 os0 := by
  intro K L s0 r r' m m3 m5 m6 os n stBid flush look ss ml ms hv ml6 ma6 pbufBid pm sn se litBuf oldL oldD MI
    m7 m8 m9 bfv s1 c1 m10 m11 m12 hctx hpost h3 hle hFa htbm hsn7 hL7 hD7 hby hbm8 hrd8 hbm9 hrd9 hex hLH
    hss1 hbm10 hrd10 hbm11 hrd11 hbm12 hrd12
  have hok := internalStateLayoutOK_of_init h
  have hcs := internalStateSchemaComplete_of_init h
  obtain ⟨hl1, hl2, _, _, _, hmid, hlk, hss, hml, _, hins, _, _, _, hbm35, _, _, _, _, _, _, _⟩ := hctx
  obtain ⟨_, _, _, _, stB, flB, hl1', hl2', hspre, _, _, _, _, _, hlazy⟩ := hmid
  rw [hl1] at hl1'; rw [hl2] at hl2'
  simp only [Option.some.injEq, Prod.mk.injEq, Val.ptr.injEq, Val.int.injEq, heq_eq_eq, true_and,
    and_true] at hl1' hl2'
  subst hl1' hl2'
  dsimp only at hspre hlazy
  have hspre0 := hspre
  rcases hspre with ⟨⟨⟨hlibm, sPtr, flp, strmPtr, sb, soff, dw, nI, nO, aI, aO, hargs, hsp, hstrmp, _, _,
      _, hinv, hstatusA, _, _, _, _, hpend, hsbo, _, _, _, _, _, _, _, _, _, _, _⟩, sP2, fl2, lvl, hargs2, hlvl,
      hlvl0⟩, stB3, fl3, hargs3, hx, hM22⟩
  subst hsp hstrmp
  have hst : stBid = dw.stBid := by
    simp only [List.cons.injEq, Val.ptr.injEq, and_true] at hargs; exact hargs.1
  subst hst
  obtain ⟨rfl, -⟩ := List.cons.inj hargs2
  have e3 := (List.cons.inj hargs3).1
  injection e3 with e3a _
  subst e3a
  -- invariant facts at `m`
  rcases hinv.1.2.2.2.2.2.2.2.2.2.2.2.2.1 with ⟨wbits, wsize, wmask, winSize, _, rws, rwm, rwz, wb1, wb2, wb3, wb4,
    wb5, _, _, r6', hpbR, hpba, hpnp, hhash, hpos⟩
  obtain ⟨ihS, hbits, hsS, hmS, hshS, hblkS, f1, f2, f3, f4, f5, g1, g2, g3, g4, g5, g6, g7, f6', hmbS, k1, k2, k3,
    k4, k5, _⟩ := hhash
  obtain ⟨bsS, mlS, pmS, maS, ssS, msS, lkS, plS, _, _, _, _, insS, _, hwS, wblk,
    q1, q2, q3, q4, q5, q6, q7, q8, _, _, _, _, q13, _, q15, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12,
    hwb, hwbytes⟩ := hpos
  have e5 : ssS = ss := Option.some.inj (q5.symm.trans hss)
  have e7 : lkS = look := Option.some.inj (q7.symm.trans hlk)
  have e2 : mlS = ml := Option.some.inj (q2.symm.trans hml)
  subst ssS lkS mlS
  rcases hinv.1.2.2.2.2.2.2.2.2.2.2.2.1 with ⟨_, _, lastFlushS, levelS, strategyS, _, _, _, r3l, r5l, _, _, r6l, _, _⟩
  have hmatch := hinv.2.1.2.2 ml maS look levelS strategyS lastFlushS bsS ss insS q2 q4 q7 r5l r6l r3l q1 q5 q13
  obtain ⟨hma1', hmllk⟩ := hmatch.1 h3
  subst hma1'
  have hlf : ∃ lf, readIntField? prog.tags m (.ptr dw.stBid 0) "internal_state" "last_flush" = some lf ∧ lf ≠ -2 :=
    hx.1
  rcases hinv.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1 with ⟨lbS, _, _, _, snS, seS, _, _, mtS, _, _, _, pblook,
      rlb, _, _, _, _, rsym, r7, r8, _, _, rmt, _, _, _, kk1, kk2, _, kk4, kk5, _, _, _, _, _, _, _,
      pb1, _, _, _, _, _, pb7⟩
  -- the optional `INSERT_STRING`
  obtain ⟨hbm56, _, ⟨ms6, hms6⟩, _, _, _, _, _, _, ⟨sblk6, hsb6, _⟩, _, _, hlk1, hlk32⟩ := hpost
  have hFHB : FastHeadBound prog.tags m dw := (hlazy sb soff dw rfl hinv).2
  obtain ⟨hfr, hhdB3, hprvB3, _, _, _, _, hlib3, heff3⟩ :=
    dbG3_stage h hinv hlibm hlvl hlvl0 rmt f3 rws q5 q7 hlk1 q13 hFHB hins
  obtain ⟨_, hs_r', _, _, _, _, _, rpm6, _, _, h258, hss32, _, ⟨hpm32, hud1⟩, hud, _, hne, _,
    ⟨pblkF, hpbF, _, _, hpszF⟩, hlim1, hlim2, hsymbuf6, hsn6, hse6, hL6, hL6lt, hD6, hD6lt⟩ := hFa
  obtain ⟨sblk0, hsb0, hk0, hrw0, hsz0, hal0⟩ := hinv.1.2.1
  obtain ⟨s3, hs3, _, _⟩ := hfr.2 sblk0 hsb0
  obtain ⟨s5, hs5, _, _⟩ := hbm35.blkRel s3 hs3
  have RV6 : ∀ (off : Nat) (ty : CTy), off < 2 ^ 63 →
      (∀ j < sizeofTy prog.tags ty, ¬ (128 ≤ off + j ∧ off + j < 132) ∧ ¬ (160 ≤ off + j ∧ off + j < 188)) →
      Sem.readVal prog.tags m6 dw.stBid (Int64.ofNat off) ty = Sem.readVal prog.tags m dw.stBid (Int64.ofNat off) ty := by
    intro off ty hlt hd
    rw [hbm56.readVal_nat_unchanged hs5 hlt (fun j hj hP => (hd j hj).2 (by omega)),
      hbm35.readVal_nat_unchanged hs3 hlt (fun j hj hP => (hd j hj).2 (by omega)),
      hfr.readVal_st hsb0 hlt (fun j hj hP => (hd j hj).1 hP)]
  -- `sym_next`, `sym_end`, `sym_buf` at `m6` are the values at `m`
  obtain ⟨hsn32, hsnm⟩ := dbS2_rv_of_nat hok (by deflate_schema_field_tac) r7
  obtain ⟨hse32, hsem⟩ := dbS2_rv_of_nat hok (by deflate_schema_field_tac) r8
  have hsn6' : Sem.readVal prog.tags m6 dw.stBid (Int64.ofNat 5900) (.int .u32) =
      some (.int .u32 (BitVec.ofNat 32 sn)) := hsn6
  have hse6' : Sem.readVal prog.tags m6 dw.stBid (Int64.ofNat 5904) (.int .u32) =
      some (.int .u32 (BitVec.ofNat 32 se)) := hse6
  have hlc573 : rlLIdx ml < 573 := by have := (rlLIdx_eq h3 h258).2; omega
  have hdc30 : fdDCode (dbM2_ud ss pm) < 30 := fdDCode_lt h hud1 hud
  have hu4 : ∀ off, (∀ j < 4, ¬ (128 ≤ off + j ∧ off + j < 132) ∧ ¬ (160 ≤ off + j ∧ off + j < 188)) →
      ∀ j < sizeofTy prog.tags (.int .u32), ¬ (128 ≤ off + j ∧ off + j < 132) ∧ ¬ (160 ≤ off + j ∧ off + j < 188) := by
    intro off hd j hj; rw [sizeofTy_int] at hj; exact hd j hj
  have esn : snS = sn := by
    have h1 := RV6 5900 (.int .u32) (by omega) (hu4 _ (fun j hj => ⟨by omega, by omega⟩))
    rw [hsnm] at h1
    exact dbS2_rf_u32 hsn32 (by omega) h1 hsn6'
  have ese : seS = se := by
    have h1 := RV6 5904 (.int .u32) (by omega) (hu4 _ (fun j hj => ⟨by omega, by omega⟩))
    rw [hsem] at h1
    exact dbS2_rf_u32 hse32 (by omega) h1 hse6'
  rw [esn] at r7 pb7; rw [ese] at r8
  -- `sym_buf`: the pending buffer of the tally is `dw.pbufBid`, at offset `lit_bufsize`
  have hsymm : Sem.readVal prog.tags m dw.stBid (Int64.ofNat 5888) (.ptr (.typedef "uchf" (.typedef "uch" (.int .u8)))) =
      some (.ptr dw.pbufBid (Int64.ofNat lbS)) := by
    simpa using readVal_of_readField?_schema hok rfl fd_sym_buf rsym
  have hsy6 : Sem.readVal prog.tags m6 dw.stBid (Int64.ofNat 5888) (.ptr (.typedef "uchf" (.typedef "uch" (.int .u8)))) =
      some (.ptr pbufBid (Int64.ofNat litBuf)) := hsymbuf6
  rw [RV6 5888 _ (by omega) (fun j hj => by rw [sizeofTy_ptr] at hj; exact ⟨by omega, by omega⟩), hsymm] at hsy6
  simp only [Option.some.injEq, Val.ptr.injEq] at hsy6
  obtain ⟨epbuf, elb⟩ := hsy6
  subst pbufBid
  have elb' : lbS = litBuf := by
    have := congrArg Int64.toInt elb
    rw [TreesBuild.int64_ofNat_toInt _ (by omega), TreesBuild.int64_ofNat_toInt _ (by omega)] at this
    exact_mod_cast this
  subst lbS
  -- the insert loop's exit
  obtain ⟨_, _, _, _, _, stB', hb, pb, hs', ws', c0, j0, hblk0, pblk0, hsl, hc0, hj0, hc1, hpl9, hF, hP, _, _⟩ := hex
  have hsrM : (dbH2_rM MI r' bfv).lookup "s" = some (.ptr dw.stBid 0, huffSPtrTy) := by
    unfold dbH2_rM; rw [RegEnv.lookup_set_ne _ _ _ (by decide)]
    simp only [RegEnv.lookup_cons, string_beq_eq_decide, String.reduceEq, decide_false, Bool.false_eq_true,
      ↓reduceIte]
    exact hs_r'
  dsimp only at hsl hc0 hj0
  rw [hsrM] at hsl
  simp only [Option.some.injEq, Prod.mk.injEq, Val.ptr.injEq, and_true] at hsl
  subst stB'
  have hss9 : Sem.readVal prog.tags m9 dw.stBid (Int64.ofNat 172) (.int .u32) =
      some (.int .u32 (BitVec.ofNat 32 ss)) :=
    (dbS2_ss9 hsb0 hfr hbm35 hbm56 htbm hbm8 hbm9 (by rw [sizeofTy_int]; rfl)).trans
      (dbS2_rv_of_nat hok (by deflate_schema_field_tac) q5).2
  have ec0 : c0 = ss := by
    obtain ⟨h1, h2⟩ := dbS2_rv_of_nat hok (by deflate_schema_field_tac) hc0
    exact dbS2_rf_u32 h1 hss32 h2 hss9
  have ej0 : j0 = ml - 2 := by
    obtain ⟨h1, h2⟩ := dbS2_rv_of_nat hok (by deflate_schema_field_tac) hj0
    rw [dbS2_w2_sub h3 h258] at hrd9
    exact dbS2_rf_u32 h1 (by omega) h2 hrd9
  subst c0 j0
  have ebv : BitVec.ofNat IntKind.u32.bits c1 = BitVec.ofNat IntKind.u32.bits (ss + (ml - 2)) := by
    obtain ⟨_, h2⟩ := dbS2_rv_of_nat hok (by deflate_schema_field_tac) hc1
    have := hss1.symm.trans h2
    simp only [Option.some.injEq] at this
    exact eq_of_heq (Val.int.inj this).2
  rw [ebv] at hrd12
  have hwin2 : ss + look ≤ 2 * wsize := by
    have : 2 ^ wbits ≤ 2 ^ 15 := Nat.pow_le_pow_right (by decide) wb2
    omega
  have hdc61 : fdDCode (dbM2_ud ss pm) < 61 := by omega
  have hws16 : wsize ≤ 32768 := by
    have : 2 ^ wbits ≤ 2 ^ 15 := Nat.pow_le_pow_right (by decide) wb2
    omega
  -- the field frame `m → m12` and the changed fields at `m12`
  have hrfE := dbS2_prevFrame (tags := prog.tags) hok hcs hlc573 hdc61 hsb0 (Or.inr hfr) hbm35 hbm56 htbm hbm8 hbm9
    hF hbm10 hbm11 hbm12
  have hms6' : Sem.readVal prog.tags m6 dw.stBid (Int64.ofNat 176) (.int .u32) =
      some (.int .u32 (BitVec.ofNat 32 (ms6 % 2 ^ 32))) := by
    rw [hms6, show BitVec.ofNat 32 (ms6 % 2 ^ 32) = BitVec.ofNat 32 ms6 from by
      apply BitVec.eq_of_toNat_eq; simp]
  obtain ⟨hml12, hma12, hpl12, hss12, hlk12, hsn12, hms12, hpm12⟩ :=
    dbS2_prevVals hok hcs hsb6 htbm hbm8 hbm9 hF hbm10 hbm11 hbm12 hms6' rpm6 hsn7 hrd8 hpl9 hrd10 hrd11 hrd12
      (by omega) h258 (by omega) hlk32 hlim2 (by omega) (Nat.mod_lt _ (by decide)) hpm32 (by omega) (by omega)
  have hss12' : readNatField? prog.tags m12 (.ptr dw.stBid 0) "internal_state" "strstart" = some (ss + (ml - 1)) := by
    rw [hss12]; congr 1; omega
  -- distinctness of the owned blocks
  have hnd := hinv.1.1
  simp only [DeflateWitness.ownedList, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
    not_or] at hnd
  have hne_sp : dw.stBid ≠ dw.prevBid := hnd.1.2.1
  have hne_sh : dw.stBid ≠ dw.headBid := hnd.1.2.2.1
  have hne_ph : dw.prevBid ≠ dw.headBid := hnd.2.2.1.1
  have hne_sP : dw.stBid ≠ dw.pbufBid := hnd.1.2.2.2
  have hne_hP : dw.headBid ≠ dw.pbufBid := hnd.2.2.2.1
  have hne_pP : dw.prevBid ≠ dw.pbufBid := hnd.2.2.1.2
  -- the `head` / `prev` blocks at the loop entry `m9` are those at `m3`
  have e9 : ∀ b, b ≠ dw.stBid → b ≠ dw.pbufBid → m9.blocks b = m3.blocks b := fun b h1 h2 =>
    (hbm9.otherEq b h1).trans ((hbm8.otherEq b h1).trans ((htbm.otherEq b h1 h2).trans
      ((hbm56.otherEq b h1).trans (hbm35.otherEq b h1))))
  have e12 : ∀ b, b ≠ dw.stBid → m12.blocks b = s1.mem.blocks b := fun b h1 =>
    (hbm12.otherEq b h1).trans ((hbm11.otherEq b h1).trans (hbm10.otherEq b h1))
  obtain ⟨pblkM, hpbM, _, _, _, _⟩ := hpbR
  obtain ⟨hblk3, hhb3, hhme3⟩ := hhdB3 hblkS hmbS
  obtain ⟨pblk3, hpb3, hpme3⟩ := hprvB3 pblkM hpbM
  -- the loop entry reads at `m9`
  have hF9 := dbS2_frame9 hok hcs hlc573 hdc61 hsb0 hfr hbm35 hbm56 htbm hbm8 hbm9
  have hN9 : ∀ fld, fld ∉ dbS2_L11 →
      readNatField? prog.tags m9 (.ptr dw.stBid 0) "internal_state" fld =
        readNatField? prog.tags m (.ptr dw.stBid 0) "internal_state" fld :=
    fun fld hf => by unfold readNatField?; rw [hF9 fld hf]
  have hlk9 : readNatField? prog.tags m9 (.ptr dw.stBid 0) "internal_state" "lookahead" =
      some (look - (ml - 1)) := by
    obtain ⟨s8, hs8, _, _⟩ : ∃ s8, m8.blocks dw.stBid = some s8 ∧ True ∧ True := by
      obtain ⟨s3', hs3', _, _⟩ := hfr.2 sblk0 hsb0
      obtain ⟨s5', hs5', _, _⟩ := hbm35.blkRel s3' hs3'
      obtain ⟨s6', hs6', _, _⟩ := hbm56.blkRel s5' hs5'
      obtain ⟨s7', hs7', _, _⟩ := htbm.blk1Rel s6' hs6'
      obtain ⟨s8', hs8', _, _⟩ := hbm8.blkRel s7' hs7'
      exact ⟨s8', hs8', trivial, trivial⟩
    refine readNatField?_of_readVal_u32_bl hok (fd := ⟨"lookahead", 180, .typedef "uInt" (.int .u32), 4, 4⟩)
      (by deflate_schema_field_tac) rfl ?_ (by omega)
    rw [hbm9.readVal_nat_unchanged (off := 180) (ty := .int .u32) hs8 (by omega) (fun j hj hP => by
      rw [sizeofTy_int] at hj; dsimp only [IntKind.bytes, IntKind.bits] at hj; omega), hrd8, dbS2_w1_sub (by omega) h258 (by omega) hlk32]
  obtain ⟨⟨hblk12', hhb12', hhme12⟩, ⟨pblk12', hpb12', hpme12⟩, hnp12, hHG12, ⟨ih12, hih12, hihlt⟩, hbnd⟩ :=
    hLH dw.stBid dw.headBid dw.prevBid hblk3 pblk3 ss (ml - 2) (look - (ml - 1)) insS hsS wsize hsrM hc0 hj0 hlk9
      ((hN9 "insert" (by decide)).trans q13) ((hF9 "head" (by decide)).trans f6') ((hF9 "prev" (by decide)).trans r6')
      ((hN9 "hash_size" (by decide)).trans f3) ((hN9 "w_size" (by decide)).trans rws)
      ((e9 _ (Ne.symm hne_sh) (hne_hP)).trans hhb3) ((e9 _ (Ne.symm hne_sp) hne_pP).trans hpb3)
  -- the state block along the chain
  obtain ⟨s3, hs3, hm3, _⟩ := hfr.2 sblk0 hsb0
  obtain ⟨s5, hs5, hm5, _⟩ := hbm35.blkRel s3 hs3
  obtain ⟨s6', hs6', hm6, _⟩ := hbm56.blkRel s5 hs5
  obtain ⟨s7, hs7, hm7, _⟩ := htbm.blk1Rel s6' hs6'
  obtain ⟨s8, hs8, hm8, _⟩ := hbm8.blkRel s7 hs7
  obtain ⟨s9, hs9, hm9, _⟩ := hbm9.blkRel s8 hs8
  obtain ⟨s9', hs9', hm9', _⟩ := hF.2.2 s9 hs9
  obtain ⟨s10, hs10, hm10, _⟩ := hbm10.blkRel s9' hs9'
  obtain ⟨s11, hs11, hm11, _⟩ := hbm11.blkRel s10 hs10
  obtain ⟨s12, hs12, hm12, _⟩ := hbm12.blkRel s11 hs11
  have hmS : BlockMetaEq sblk0 s12 :=
    hm3.trans (hm5.trans (hm6.trans (hm7.trans (hm8.trans (hm9.trans (hm9'.trans (hm10.trans
      (hm11.trans hm12))))))))
  -- the loop frame's blocks are `head` / `prev`
  obtain ⟨hPpv, hPhd, _⟩ := hP
  have ehb : hb = dw.headBid := by
    have h1 := (dbS2_k_frame_readField hok hcs hF hs9 (by decide : "head" ∉ (["ins_h", "strstart", "prev_length"] : List String))).trans
      ((hF9 "head" (by decide)).trans f6')
    have := Option.some.inj (hPhd.symm.trans h1); injection this
  have epb : pb = dw.prevBid := by
    have h1 := (dbS2_k_frame_readField hok hcs hF hs9 (by decide : "prev" ∉ (["ins_h", "strstart", "prev_length"] : List String))).trans
      ((hF9 "prev" (by decide)).trans r6')
    have := Option.some.inj (hPpv.symm.trans h1); injection this
  subst ehb epb
  -- the pending buffer block
  obtain ⟨pblk7, hpb7, hpme7, hpby7⟩ := htbm.blk2Rel pblkF hpbF
  have hpb12 : m12.blocks dw.pbufBid = some pblk7 :=
    (e12 _ hne_sP.symm).trans ((hF.2.1 _ hne_sP.symm hne_hP.symm hne_pP.symm).trans
      ((hbm9.otherEq _ hne_sP.symm).trans ((hbm8.otherEq _ hne_sP.symm).trans hpb7)))
  have hpb6m : m6.blocks dw.pbufBid = m.blocks dw.pbufBid :=
    (hbm56.otherEq _ hne_sP.symm).trans ((hbm35.otherEq _ hne_sP.symm).trans
      (hfr.1 _ hne_sP.symm hne_hP.symm hne_pP.symm))
  have epbk : pblook = pblkF := Option.some.inj (pb1.symm.trans (hpb6m.symm.trans hpbF))
  rw [epbk] at pb7
  -- the arm's `LocalEffect`
  have heff12 : LocalEffect m m12 os os []
      (fun b => b = dw.stBid ∨ b = dw.pbufBid ∨ b = dw.headBid ∨ b = dw.prevBid) (fun _ => False) (fun _ => False) := by
    refine dbS2_localEffect_of ?_ (fun b hb => ?_) (fun b blk hA hb => ?_) (fun b hA => ?_)
    · exact Nat.le_trans heff3.1 (Nat.le_trans hbm35.nextLe (Nat.le_trans hbm56.nextLe (Nat.le_trans htbm.nextLe
        (Nat.le_trans hbm8.nextLe (Nat.le_trans hbm9.nextLe (Nat.le_trans hF.1 (Nat.le_trans hbm10.nextLe
          (Nat.le_trans hbm11.nextLe hbm12.nextLe))))))))
    · simp only [not_or] at hb
      obtain ⟨h1, h2, h3', h4⟩ := hb
      rw [e12 b h1, hF.2.1 b h1 h3' h4, e9 b h1 h2, hfr.1 b h1 h3' h4]
    · rcases hA with rfl | rfl | rfl | rfl
      · rw [hsb0, Option.some.injEq] at hb; subst hb; exact ⟨s12, hs12, hmS⟩
      · rw [← hpb6m, hpbF, Option.some.injEq] at hb; subst hb; exact ⟨pblk7, hpb12, hpme7⟩
      · rw [hmbS, Option.some.injEq] at hb; subst hb
        exact ⟨hblk12', (e12 _ hne_sh.symm).trans hhb12', hhme3.trans hhme12⟩
      · rw [hpbM, Option.some.injEq] at hb; subst hb
        exact ⟨pblk12', (e12 _ hne_sp.symm).trans hpb12', hpme3.trans hpme12⟩
    · rcases hA with rfl | rfl | rfl | rfl
      · rw [hsb0]; rfl
      · rw [← hpb6m, hpbF]; rfl
      · rw [hmbS]; rfl
      · rw [hpbM]; rfl
  -- the symbol-tree facts at `m`
  have hsym_inv : DeflateSymTreeInv prog.tags m dw := hinv.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hsym_inv' := hsym_inv
  dsimp only [DeflateSymTreeInv] at hsym_inv'
  rcases hsym_inv' with ⟨lb_s, sn_s, _, _, pb_s, hlb_s, hsn_s, hol, hsl, hpb_s, hol0, hsl0, hsn_mod, _, _, _, _⟩
  rw [rlb, Option.some.injEq] at hlb_s; subst hlb_s; rw [r7, Option.some.injEq] at hsn_s; subst hsn_s
  rw [← hpb6m, hpbF, Option.some.injEq] at hpb_s; subst hpb_s
  subst hol0 hsl0
  -- reads at `m12` of the tree slots, from `m7`
  have TR7 : ∀ (off : Nat) (ty : CTy), off < 2 ^ 63 →
      (∀ j < sizeofTy prog.tags ty, ¬ (160 ≤ off + j ∧ off + j < 188) ∧ ¬ (128 ≤ off + j ∧ off + j < 132)) →
      Sem.readVal prog.tags m12 dw.stBid (Int64.ofNat off) ty = Sem.readVal prog.tags m7 dw.stBid (Int64.ofNat off) ty := by
    intro off ty hlt hd
    obtain ⟨mV, hV, hVb⟩ := dbS2_k_frame_virt hF hs9
    rw [hbm12.readVal_nat_unchanged hs11 hlt (fun j hj hP => (hd j hj).1 (by omega)),
      hbm11.readVal_nat_unchanged hs10 hlt (fun j hj hP => (hd j hj).1 (by omega)),
      hbm10.readVal_nat_unchanged hs9' hlt (fun j hj hP => (hd j hj).1 (by omega)),
      ← readVal_eq_of_blocks_eq prog.tags hVb, hV.readVal_nat_unchanged hs9 hlt (fun j hj hP => by
        unfold dbH2_LoopMod at hP; rcases hP with hP | hP | hP
        · exact (hd j hj).2 hP
        · exact (hd j hj).1 (by omega)
        · exact (hd j hj).1 (by omega)),
      hbm9.readVal_nat_unchanged hs8 hlt (fun j hj hP => (hd j hj).1 (by omega)),
      hbm8.readVal_nat_unchanged hs7 hlt (fun j hj hP => (hd j hj).1 (by omega))]
  have hRv := fun (off : Nat) (ty : CTy) (hlt : off < 2 ^ 63)
      (hd : ∀ j < sizeofTy prog.tags ty, ¬ dbS2_Mod (rlLIdx ml) (fdDCode (dbM2_ud ss pm)) (off + j)) =>
    dbS2_prevFrameRV (tags := prog.tags) hsb0 (Or.inr hfr) hbm35 hbm56 htbm hbm8 hbm9 hF hbm10 hbm11 hbm12 hlt hd
  have hu16 : ∀ (P : Nat → Prop) off, (∀ j < 2, ¬ P (off + j)) → ∀ j < sizeofTy prog.tags (.int .u16), ¬ P (off + j) := by
    intro P off hd j hj; rw [sizeofTy_int] at hj; exact hd j hj
  have hu16' : ∀ off, (∀ j < 2, ¬ (160 ≤ off + j ∧ off + j < 188) ∧ ¬ (128 ≤ off + j ∧ off + j < 132)) →
      ∀ j < sizeofTy prog.tags (.int .u16), ¬ (160 ≤ off + j ∧ off + j < 188) ∧ ¬ (128 ≤ off + j ∧ off + j < 132) := by
    intro off hd j hj; rw [sizeofTy_int] at hj; exact hd j hj
  have hlslot12 : Sem.readVal prog.tags m12 dw.stBid (Int64.ofNat (212 + 4 * rlLIdx ml)) (.int .u16) =
      some (.int .u16 (BitVec.ofNat 16 (oldL + 1))) := by
    rw [TR7 _ _ (by omega) (hu16' _ (fun j hj => ⟨by omega, by omega⟩))]; simpa using hL7
  have hdslot12 : Sem.readVal prog.tags m12 dw.stBid (Int64.ofNat (2504 + 4 * fdDCode (dbM2_ud ss pm))) (.int .u16) =
      some (.int .u16 (BitVec.ofNat 16 (oldD + 1))) := by
    rw [TR7 _ _ (by omega) (hu16' _ (fun j hj => ⟨by omega, by omega⟩))]; simpa using hD7
  have hlslotm : Sem.readVal prog.tags m dw.stBid (Int64.ofNat (212 + 4 * rlLIdx ml)) (.int .u16) =
      some (.int .u16 (BitVec.ofNat 16 oldL)) := by
    rw [← RV6 _ _ (by omega) (fun j hj => by
      rw [sizeofTy_int] at hj; dsimp only [IntKind.bytes, IntKind.bits] at hj; exact ⟨by omega, by omega⟩)]
    simpa using hL6
  have hdslotm : Sem.readVal prog.tags m dw.stBid (Int64.ofNat (2504 + 4 * fdDCode (dbM2_ud ss pm))) (.int .u16) =
      some (.int .u16 (BitVec.ofNat 16 oldD)) := by
    rw [← RV6 _ _ (by omega) (fun j hj => by
      rw [sizeofTy_int] at hj; dsimp only [IntKind.bytes, IntKind.bits] at hj; exact ⟨by omega, by omega⟩)]
    simpa using hD6
  -- the symbol-tree invariant at `m12`
  have hnE : ∀ fld, fld ∉ dbS2_L11 →
      readNatField? prog.tags m12 (.ptr dw.stBid 0) "internal_state" fld =
        readNatField? prog.tags m (.ptr dw.stBid 0) "internal_state" fld :=
    fun fld hf => by unfold readNatField?; rw [hrfE fld hf]
  obtain ⟨hlidx_eq, hlidx⟩ := rlLIdx_eq h3 h258
  obtain ⟨hdcE, hdE⟩ := fdDCode_eq hud1 hud
  have hb7 := hby pblk7 hpb7
  have hsym12 : DeflateSymTreeInv prog.tags m12 dw := by
    refine deflateSymTreeInv_tally_dist (b0 := UInt8.ofNat ((dbM2_ud ss pm) % 256))
      (b1 := UInt8.ofNat ((dbM2_ud ss pm) / 256)) (b2 := UInt8.ofNat (ml - 3)) (lcode := rlLIdx ml)
      (dcode := fdDCode (dbM2_ud ss pm)) hsym_inv rlb r7 (hpb6m.symm.trans hpbF) ((hnE _ (by decide)).trans rlb) hsn12
      ((hnE _ (by decide)).trans hol) ((hnE _ (by decide)).trans hsl) hpb12
      (fun j hj => hpby7 _ (by omega)) hb7.1 hb7.2.1 hb7.2.2 (by rw [hdE]; exact hud1) (by rw [hdE]; exact hud)
      hlidx_eq hlidx hdcE hdc30
      (fun i hi hne' => hRv _ _ (by omega) (hu16 _ _ (fun j hj => by unfold dbS2_Mod; omega)))
      (fun v hv => by
        rw [hlslotm] at hv
        have hv2 := eq_of_heq (Val.int.inj (Option.some.inj hv)).2
        subst hv2
        rw [hlslot12, bv16_ofNat_succ])
      (fun i hi hne' => hRv _ _ (by omega) (hu16 _ _ (fun j hj => by unfold dbS2_Mod; omega)))
      (fun v hv => by
        rw [hdslotm] at hv
        have hv2 := eq_of_heq (Val.int.inj (Option.some.inj hv)).2
        subst hv2
        rw [hdslot12, bv16_ofNat_succ])
      (fun i hi => hRv _ _ (by omega) (hu16 _ _ (fun j hj => by unfold dbS2_Mod; omega)))
  -- `LibGlobalsOk` at `m12`
  obtain ⟨_, hhbk, hhk0, _⟩ := hinv.1.owned_heap dw.headBid (by simp [DeflateWitness.ownedList])
  obtain ⟨_, hpvk, hpvk0, _⟩ := hinv.1.owned_heap dw.prevBid (by simp [DeflateWitness.ownedList])
  obtain ⟨_, hpbk, hpk0, _⟩ := hinv.1.owned_heap dw.pbufBid (by simp [DeflateWitness.ownedList])
  have hlib12 : LibGlobalsOk prog gEnv m0 os0 m12 os := by
    refine LocalEffect.to_libGlobalsOk hlibm heff12
      (fun x hm0x hne' => ⟨fun ht => touchesBlock_nil x ht, ?_, fun hf => hf⟩)
    rcases Option.isSome_iff_exists.mp hm0x with ⟨blk0, hblk0⟩
    have hro0 := hlibm.2.1.1 x blk0 hblk0 hne'
    have hinit := (hlibm.2.2.roGlobals x hm0x hne').trans hblk0
    rintro (e | e | e | e) <;> subst e
    · rw [hsb0, Option.some.injEq] at hinit; subst hinit; rw [hk0] at hro0; cases hro0.2
    · rw [hpbk, Option.some.injEq] at hinit; subst hinit; rw [hpk0] at hro0; cases hro0.2
    · rw [hhbk, Option.some.injEq] at hinit; subst hinit; rw [hhk0] at hro0; cases hro0.2
    · rw [hpvk, Option.some.injEq] at hinit; subst hinit; rw [hpvk0] at hro0; cases hro0.2
  -- other frame facts
  have hsb' := hsbo
  simp only [DeflateWitness.ownedList, List.mem_cons, List.not_mem_nil, or_false, not_or] at hsb'
  have hother : ∀ b, b ≠ dw.stBid → b ≠ dw.pbufBid → b ≠ dw.headBid → b ≠ dw.prevBid →
      m12.blocks b = m.blocks b := fun b h1 h2 h3' h4 => by
    rw [e12 b h1, hF.2.1 b h1 h3' h4, e9 b h1 h2, hfr.1 b h1 h3' h4]
  have hsb12 : m12.blocks sb = m.blocks sb := hother sb hsb'.1 hsb'.2.2.2.2 hsb'.2.2.2.1 hsb'.2.2.1
  have hwin12 : m12.blocks dw.winBid = m.blocks dw.winBid :=
    hother _ (Ne.symm hnd.1.1) hnd.2.1.2.2 hnd.2.1.2.1 hnd.2.1.1
  have hih12' : readNatField? prog.tags m12 (.ptr dw.stBid 0) "internal_state" "ins_h" = some ih12 := by
    obtain ⟨hih32, hih_t⟩ := dbS2_rv_of_nat hok (by deflate_schema_field_tac) hih12
    refine readNatField?_of_readVal_u32_bl hok (fd := ⟨"ins_h", 128, .typedef "uInt" (.int .u32), 4, 4⟩)
      (by deflate_schema_field_tac) rfl ?_ hih32
    rw [hbm12.readVal_nat_unchanged (off := 128) (ty := .int .u32) hs11 (by omega) (fun j hj hP => by
        rw [sizeofTy_int] at hj; dsimp only [IntKind.bytes, IntKind.bits] at hj; omega),
      hbm11.readVal_nat_unchanged (off := 128) (ty := .int .u32) hs10 (by omega) (fun j hj hP => by
        rw [sizeofTy_int] at hj; dsimp only [IntKind.bytes, IntKind.bits] at hj; omega),
      hbm10.readVal_nat_unchanged (off := 128) (ty := .int .u32) hs9' (by omega) (fun j hj hP => by
        rw [sizeofTy_int] at hj; dsimp only [IntKind.bytes, IntKind.bits] at hj; omega)]
    exact hih_t
  have hroom : sn + 3 ≤ se := hx.2.1 sn se r7 r8
  have hdiff : ∀ bks, readIntField? prog.tags m (.ptr dw.stBid 0) "internal_state" "block_start" = some bks →
      ((ss + (ml - 1) : Nat) : Int) - bks ≤ 2 ^ 30 := by
    intro bks hb
    obtain ⟨ma, hm, _, _, hI2⟩ := hx.2.2.1 ss bks sn se hss hb r7 r8
    have ema := Option.some.inj (q4.symm.trans hm)
    subst ema
    push_cast; omega
  -- the core and full invariant at `m12`
  have hcore : DeflateStateInvCore prog.tags gEnv m12 (.ptr sb soff) dw := by
    refine dbS2_coreEmit (k := ml - 1) (lc := rlLIdx ml) (dc := fdDCode (dbM2_ud ss pm)) hinv.1 hsb12 hwin12
      (fun pblk' hp' => by
        rw [hpbM, Option.some.injEq] at hp'; subst hp'
        exact ⟨pblk12', (e12 _ hne_sp.symm).trans hpb12', hpme3.trans hpme12⟩)
      (fun hblk' hh' => by
        rw [hmbS, Option.some.injEq] at hh'; subst hh'
        exact ⟨hblk12', (e12 _ hne_sh.symm).trans hhb12', hhme3.trans hhme12⟩)
      (fun ws hws => by
        have e := Option.some.inj (rws.symm.trans hws); subst e
        exact hnp12.congr_block (e12 _ hne_sp.symm))
      ⟨s12, hs12, hmS.2.2.2.1.trans hk0, hmS.2.2.1.trans hrw0, by rw [hmS.1]; exact hsz0,
        by rw [hmS.2.1]; exact hal0⟩
      hrfE hml hml12 (by decide) hms12 hpm12 hma12 hpl12 hlk hlk12 hss hss12' r7 hsn12 r8 hroom (by omega) hdiff
      hlvl hlvl0 hpend (fun pblk hp => ?_) hlc573
      (fun off h1 h2 ty hsz => hRv off ty (by omega) (fun j hj hP => by unfold dbS2_Mod at hP; omega))
      (fun i hi hne' => hRv _ _ (by omega) (hu16 _ _ (fun j hj => by unfold dbS2_Mod; omega)))
      (fun i hi => hRv _ _ (by omega) (hu16 _ _ (fun j hj => by unfold dbS2_Mod; omega)))
      ⟨_, hlslot12⟩ hdc61
      (fun i hi hne' => hRv _ _ (by omega) (hu16 _ _ (fun j hj => by unfold dbS2_Mod; omega)))
      (fun i hi => hRv _ _ (by omega) (hu16 _ _ (fun j hj => by unfold dbS2_Mod; omega)))
      ⟨_, hdslot12⟩ hsym12 (ih' := ih12)
      (fun hs' hhs' => by have e := Option.some.inj (f3.symm.trans hhs'); subst e; exact hihlt) hih12'
      (fun hs' ws' hhs' hws' => by
        have e1 := Option.some.inj (f3.symm.trans hhs'); have e2 := Option.some.inj (rws.symm.trans hws')
        subst e1 e2
        have := dbD4_HG.congr (e12 _ hne_sh.symm) (e12 _ hne_sp.symm) hHG12
        rwa [show ss + (ml - 2) + 1 = ss + (ml - 1) by omega] at this)
    rw [← hpb6m, hpbF, Option.some.injEq] at hp; subst hp
    refine ⟨pblk7, hpb12, hpme7.2.2.2.1, hpme7.2.2.1, hpme7.1, hpme7.2.1, fun lb hlb' j hj => ?_⟩
    have elb : lb = litBuf := Option.some.inj (hlb'.symm.trans rlb)
    subst elb
    by_cases hjs : j < sn
    · rw [hpby7 _ (by omega)]; exact pb7 j hjs
    · by_cases hj0 : j = sn
      · subst hj0; exact ⟨_, hb7.1⟩
      · by_cases hj1 : j = sn + 1
        · subst hj1; exact ⟨_, by rw [← Nat.add_assoc]; exact hb7.2.1⟩
        · have hj2 : j = sn + 2 := by omega
          subst hj2; exact ⟨_, by rw [← Nat.add_assoc]; exact hb7.2.2⟩
  have hrest : DeflateStateRestExtra prog.tags m12 dw :=
    dbS2_restEmit (k := ml - 1) hinv.2 hrfE q13
      (fun hs' hhs' i hi => by
        have e := Option.some.inj (f3.symm.trans hhs'); subst e
        obtain ⟨hv', hrv', hc'⟩ := hbnd i hi
        refine ⟨hv', by rw [readVal_eq_of_blocks_eq prog.tags (e12 _ hne_sh.symm)]; exact hrv', ?_⟩
        omega)
      (by omega) hml hml12 (by decide) hlk hlk12 hss hss12' q4 hma12 hlvl hlvl0 hlf
  have hinv12 : DeflateStateInv prog.tags gEnv m12 (.ptr sb soff) dw := ⟨hcore, hrest⟩
  -- the step and the fast-form precondition
  obtain ⟨hstep, hFP, hlf12, hLX, hX12⟩ := dbS2_stepPre (k := ml - 1) hspre0 hlib12
    (fun sb' soff' dw' hst' hinv' => by
      have := deflateWitness_eq_of_inv hinv hinv' hst'.symm; subst this; exact heff12)
    (fun sb' soff' dw' hst' hinv' => by
      have := deflateWitness_eq_of_inv hinv hinv' hst'.symm; subst this
      have es := hinv.1.2.2.2.2.2.2.2.1.symm.trans hinv'.1.2.2.2.2.2.2.2.1
      simp only [Option.some.injEq, Val.ptr.injEq] at es
      obtain ⟨rfl, rfl⟩ := es
      exact hinv12)
    hrfE hlk hlk12 hss hss12' r7 hsn12 r8 (by omega) (by omega) (by omega) q4 hma12 hpl12 q8
  have hM22' : dbTF_M22 prog.tags m12 dw.stBid :=
    dbTF_M22.of_fields (by unfold readIntField?; rw [hrfE _ (by decide)])
      (by unfold readIntField?; rw [hrfE _ (by decide)]) hM22
  refine ⟨hFP, hstep, hM22', ⟨look - (ml - 1), hlk12, by omega⟩, fun hne => hX12 (by omega), fun _ =>
    ⟨⟨sn + 3, hsn12, by omega⟩, hlf12, hLX⟩⟩

end Zlib.Proof

import Zlib.Proof.DeflateBlocksSlowS2St2
import Zlib.Proof.DeflateBlocksSlowS2G1
import Zlib.Proof.DeflateBlocksSlowS2Ma

/-!
# `deflate_slow` lazy-literal arm, `bflush = 0`: the memory-level obligation (`Zlib.Proof.DeflateBlocksSlowS2H`)

`dbS2_maNoFlushMem2_holds : dbS2_MaNoFlushMemObl2` — after `_tr_tally_lit` (room left), `strstart++;
lookahead--`: the `DeflateBlockStep` from the loop-head memory and `DeflateSlowPre2` at the new memory.
`dbS2_MaNoFlushMemObl2` is `dbS2_MaNoFlushMemObl` with the `longest_match` distance `dbG7_LmDist` as a
premise (the chain has it where it builds the arms, `DeflateBlocksSlowLmPP`).
-/

namespace Zlib.Proof

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate
open Zlib.Proof.TreesCore Zlib.Proof.TreesBuild Zlib.Proof.TreesTallyDetect

/-- `dbS2_MaNoFlushMemObl` with the `longest_match` distance. -/
def dbS2_MaNoFlushMemObl2 (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) : Prop :=
  ∀ (K : ContPost) (L : Nat) (s0 : SymState) (r r' : RegEnv) (m m3 m5 m6 : Mem) (os : OSState) (n : Nat)
    (stBid : BlockId) (flush : BitVec IntKind.i32.bits) (look ss ml ms hv ml6 : Nat) (ma6 : BitVec IntKind.i32.bits),
    dbP6_ArmsCtx prog gEnv m0 os0 K L s0 r r' m m3 m5 os n stBid flush look ss ml ms hv →
    dbP6_SlowPostLm prog m5 m6 stBid look ss ml ml6 ma6 → ¬ (3 ≤ ml ∧ ml6 ≤ ml) → ma6 ≠ 0 →
    dbG7_LmDist prog m m6 stBid ss ml ml6 →
    ∀ (dw : DeflateWitness) (sn se ss6 look6 : Nat), dw.stBid = stBid → dbQ1_MaFacts prog m6 dw sn se ss6 look6 →
    ∀ (m4 : Mem) (ccv : BitVec IntKind.u8.bits) (litBuf : Nat) (pblk0 : C99.Block),
    readNatField? prog.tags m6 (.ptr dw.stBid 0) "internal_state" "lit_bufsize" = some litBuf →
    m6.blocks dw.pbufBid = some pblk0 →
    TwoBlkMut m6 m4 dw.stBid dw.pbufBid
      (fun i => (5900 ≤ i ∧ i < 5904) ∨ (212 + 4 * ccv.toNat ≤ i ∧ i < 212 + 4 * ccv.toNat + 2))
      (fun i => litBuf + sn ≤ i ∧ i < litBuf + sn + 3) →
    Sem.readVal prog.tags m4 dw.stBid 5900 (.int .u32) = some (.int .u32 (BitVec.ofNat 32 (sn + 3))) →
    Sem.readVal prog.tags m4 dw.stBid (Int64.ofNat (212 + 4 * ccv.toNat + 0)) (.int .u16) =
      some (.int .u16 (BitVec.ofNat 16 (symLtreeFreq pblk0 litBuf (sn / 3) ccv.toNat + 1))) →
    (∀ pblk4, m4.blocks dw.pbufBid = some pblk4 →
      pblk4.bytes (litBuf + sn) = .byte (UInt8.ofNat 0) ∧ pblk4.bytes (litBuf + sn + 1) = .byte (UInt8.ofNat 0) ∧
      pblk4.bytes (litBuf + sn + 2) = .byte (UInt8.ofNat ccv.toNat)) →
    sn + 3 ≠ se →
    ∀ m7, BlkMut m4 m7 stBid (fun i => (172 ≤ i ∧ i < 176) ∨ (180 ≤ i ∧ i < 184)) →
      Sem.readVal prog.tags m7 stBid (Int64.ofNat 172) (.int .u32) = some (.int .u32 (BitVec.ofNat 32 (ss6 + 1))) →
      Sem.readVal prog.tags m7 stBid (Int64.ofNat 180) (.int .u32) = some (.int .u32 (BitVec.ofNat 32 (look6 - 1))) →
      dbS2_MaEmit prog gEnv m0 os0 m m7 os stBid flush look

/-- `dbS2_MaNoFlushMemObl` once the distance is supplied. -/
theorem dbS2_maNoFlushMemObl_of {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (hD : ∀ (K : ContPost) (L : Nat) (s0 : SymState) (r r' : RegEnv) (m m3 m5 m6 : Mem) (os : OSState) (n : Nat)
      (stBid : BlockId) (flush : BitVec IntKind.i32.bits) (look ss ml ms hv ml6 : Nat) (ma6 : BitVec IntKind.i32.bits),
      dbP6_ArmsCtx prog gEnv m0 os0 K L s0 r r' m m3 m5 os n stBid flush look ss ml ms hv →
      dbP6_SlowPostLm prog m5 m6 stBid look ss ml ml6 ma6 → ¬ (3 ≤ ml ∧ ml6 ≤ ml) → ma6 ≠ 0 →
      dbG7_LmDist prog m m6 stBid ss ml ml6)
    (hM : dbS2_MaNoFlushMemObl2 prog gEnv m0 os0) : dbS2_MaNoFlushMemObl prog gEnv m0 os0 :=
  fun K L s0 r r' m m3 m5 m6 os n stBid flush look ss ml ms hv ml6 ma6 a1 a2 a3 a4 =>
    hM K L s0 r r' m m3 m5 m6 os n stBid flush look ss ml ms hv ml6 ma6 a1 a2 a3 a4
      (hD K L s0 r r' m m3 m5 m6 os n stBid flush look ss ml ms hv ml6 ma6 a1 a2 a3 a4)

private theorem dbS2h_room {sn se : Nat} (h1 : sn % 3 = 0) (h2 : se % 3 = 0) (h3 : sn + 3 ≤ se)
    (h4 : sn + 3 ≠ se) : sn + 6 ≤ se := by omega

private theorem dbS2h_rf_u32 {a b : Nat} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) {x : Option Val}
    (h1 : x = some (.int .u32 (BitVec.ofNat 32 a))) (h2 : x = some (.int .u32 (BitVec.ofNat 32 b))) : a = b := by
  rw [h1] at h2
  have h3 := congrArg BitVec.toNat (eq_of_heq (Val.int.inj (Option.some.inj h2)).2)
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at h3
  exact h3

private theorem dbS2h_rv_of_nat {tags : TypeEnv} {m : Mem} {b : BlockId} (hok : StructLayoutOK tags internalStateSchema)
    {fld : String} {off n : Nat} (hf : internalStateSchema.field? fld = some ⟨fld, off, .typedef "uInt" (.int .u32), 4, 4⟩)
    (hrn : readNatField? tags m (.ptr b 0) "internal_state" fld = some n) :
    n < 2 ^ 32 ∧ Sem.readVal tags m b (Int64.ofNat off) (.int .u32) = some (.int .u32 (BitVec.ofNat 32 n)) := by
  obtain ⟨h1, h2⟩ := readVal_u32_of_readNatField?_schema hok rfl hf rfl hrn
  refine ⟨h1, ?_⟩
  simpa [Sem.readVal, CTy.unqual, TreesBuild.int64_ofInt_natCast_b] using h2

private theorem dbS2h_u32 {tags : TypeEnv} {m : Mem} {b : BlockId} (hok : StructLayoutOK tags internalStateSchema)
    {fld : String} {off n : Nat} (hf : internalStateSchema.field? fld = some ⟨fld, off, .typedef "uInt" (.int .u32), 4, 4⟩)
    (hrv : Sem.readVal tags m b (Int64.ofNat off) (.int .u32) = some (.int .u32 (BitVec.ofNat 32 n)))
    (hn : n < 2 ^ 32) : readNatField? tags m (.ptr b 0) "internal_state" fld = some n :=
  readNatField?_of_readVal_u32_bl hok (fd := ⟨fld, off, .typedef "uInt" (.int .u32), 4, 4⟩) hf rfl hrv hn

theorem dbS2_fields_disjoint10 :
    internalStateSchema.fields.all (fun f =>
      decide (f.name ∈ dbS2_L10) ||
      decide (f.off + f.sz ≤ 128) || (decide (132 ≤ f.off) && decide (f.off + f.sz ≤ 160)) ||
      (decide (168 ≤ f.off) && decide (f.off + f.sz ≤ 172)) ||
      (decide (188 ≤ f.off) && decide (f.off + f.sz ≤ 212)) ||
      (decide (2504 ≤ f.off) && decide (f.off + f.sz ≤ 5900)) || decide (5904 ≤ f.off)) = true := by
  decide

theorem dbS2_untouched10 {fld : String} (hnf : fld ∉ dbS2_L10) (P : Nat → Prop)
    (hP : ∀ i, P i → (128 ≤ i ∧ i < 132) ∨ (160 ≤ i ∧ i < 168) ∨ (172 ≤ i ∧ i < 188) ∨
      (5900 ≤ i ∧ i < 5904) ∨ (212 ≤ i ∧ i < 2504)) :
    ∀ fd ∈ internalStateSchema.fields, fd.name = fld → ∀ j < fd.sz, ¬ P (fd.off + j) := by
  intro fd hmem hname j hj hp
  subst hname
  have := List.all_eq_true.mp dbS2_fields_disjoint10 fd hmem
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at this
  have hm := hP _ hp
  rcases this with ((((((h | h) | ⟨h1, h2⟩) | ⟨h1, h2⟩) | ⟨h1, h2⟩) | ⟨h1, h2⟩) | h)
  · exact hnf h
  all_goals omega

theorem dbS2h_ipos {tags : TypeEnv} {m : Mem} {b : BlockId} {n : Nat}
    (hok : StructLayoutOK tags internalStateSchema)
    (hrv : Sem.readVal tags m b (Int64.ofNat 164) (.int .u32) = some (.int .u32 (BitVec.ofNat 32 n)))
    (hn : n < 2 ^ 32) :
    readNatField? tags m (.ptr b 0) "internal_state" "prev_match" = some n := by
  have hf : internalStateSchema.field? "prev_match" = some ⟨"prev_match", 164, .typedef "IPos" (.int .u32), 4, 4⟩ := by
    deflate_schema_field_tac
  have hfl := hok.fieldLayoutSome _ (StructSchema.field?_mem hf).1
  rw [(StructSchema.field?_mem hf).2] at hfl
  unfold readNatField? readField?
  rw [show CTy.structTy "internal_state" = internalStateSchema.ty from rfl, hfl]
  simp only [bind, Option.bind, i64_ofInt_zero_add_bl]
  have : Sem.readVal tags m b (Int64.ofNat 164) (.typedef "IPos" (.int .u32)) =
      some (.int .u32 (BitVec.ofNat 32 n)) := by simpa [Sem.readVal, CTy.unqual] using hrv
  rw [this]
  have hn' : n % 4294967296 = n := Nat.mod_eq_of_lt hn
  simp [IntKind.signed, hn']

set_option maxHeartbeats 16000000 in
theorem dbS2_maNoFlushMem2_holds {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) : dbS2_MaNoFlushMemObl2 prog gEnv m0 os0 := by
  intro K L s0 r r' m m3 m5 m6 os n stBid flush look ss ml ms hv ml6 ma6 hctx hpost hnp hma hLD dwF sn se ss6 look6
    hstF hf m4 ccv litBuf pblk0 hlb hpb htbm hsn4 hfr4 hby hroom m7 hbm7 hrd172 hrd180
  have hok := internalStateLayoutOK_of_init h
  have hcs := internalStateSchemaComplete_of_init h
  obtain ⟨hl1, hl2, _, _, _, hmid, hlk, hss, hml, hmsC, hins, _, _, _, hbm35, hrd184, hrd164, _, _, _, _, _⟩ := hctx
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
  rcases hinv.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1 with ⟨lbS, _, _, _, snS, seS, _, _, mtS, _, _, _, pblook,
      rlb, _, _, _, _, rsym, r7, r8, _, _, rmt, _, _, _, kk1, kk2, _, kk4, kk5, _, _, _, _, _, _, _,
      pb1, _, _, _, _, _, pb7⟩
  have hlf : ∃ lf, readIntField? prog.tags m (.ptr dw.stBid 0) "internal_state" "last_flush" = some lf ∧ lf ≠ -2 :=
    hx.1
  -- the post-`longest_match` facts, the arm entry facts
  obtain ⟨hbm56, hrd160, ⟨ms6, hms6⟩, hml6look, hml6_258, hml258, _, _, hma6f, ⟨sblk6, hsb6, _⟩, hss6rv,
    hlk6rv, hlk1, hlk32⟩ := hpost
  obtain ⟨litBufF, _, _, _, _, _, _, _, _, _, _, _, _, _, hlbF, hsymbF, _, _, hseq, _, _, _, _, hsnF,
    hseF, hroomF, hssF, hlkF, _, _⟩ := hf
  -- the optional `INSERT_STRING`
  have hFHB : FastHeadBound prog.tags m dw := (hlazy sb soff dw rfl hinv).2
  obtain ⟨hfr, hhdB3, hprvB3, hnp3, ⟨ih3, hih3, hihlt⟩, hHG3, hhd3, _, heff3⟩ :=
    dbG3_stage h hinv hlibm hlvl hlvl0 rmt f3 rws q5 q7 hlk1 q13 hFHB hins
  -- identifications at `m6`
  rw [hstF] at hlbF hsymbF hsnF hseF hssF hlkF hlb htbm hsn4 hfr4
  obtain ⟨sblk0, hsb0, hk0, hrw0, hsz0, hal0⟩ := hinv.1.2.1
  obtain ⟨s3, hs3, hm3, _⟩ := hfr.2 sblk0 hsb0
  obtain ⟨s5, hs5, hm5, _⟩ := hbm35.blkRel s3 hs3
  have hF6 : ∀ fld, fld ∉ dbS2_L10 →
      readField? prog.tags m6 (.ptr dw.stBid 0) "internal_state" fld =
        readField? prog.tags m (.ptr dw.stBid 0) "internal_state" fld := by
    intro fld hnf
    have hih : fld ≠ "ins_h" := fun e => hnf (by rw [e]; decide)
    rw [hbm56.readField?_unchanged hok hcs hs5
        (dbS2_untouched10 hnf (fun i => (160 ≤ i ∧ i < 164) ∨ (176 ≤ i ∧ i < 180)) (fun i h => by omega)),
      hbm35.readField?_unchanged hok hcs hs3
        (dbS2_untouched10 hnf (fun i => (184 ≤ i ∧ i < 188) ∨ (164 ≤ i ∧ i < 168) ∨ (160 ≤ i ∧ i < 164))
          (fun i h => by omega)),
      hfr.readField?_st hok hcs hsb0 (fif_field_untouched hih)]
  have hN6 : ∀ fld, fld ∉ dbS2_L10 →
      readNatField? prog.tags m6 (.ptr dw.stBid 0) "internal_state" fld =
        readNatField? prog.tags m (.ptr dw.stBid 0) "internal_state" fld :=
    fun fld hf => by unfold readNatField?; rw [hF6 fld hf]
  have RV6 : ∀ (off : Nat) (ty : CTy), off < 2 ^ 63 →
      (∀ j < sizeofTy prog.tags ty, ¬ (128 ≤ off + j ∧ off + j < 132) ∧ ¬ (160 ≤ off + j ∧ off + j < 188)) →
      Sem.readVal prog.tags m6 dw.stBid (Int64.ofNat off) ty = Sem.readVal prog.tags m dw.stBid (Int64.ofNat off) ty := by
    intro off ty hlt hd
    rw [hbm56.readVal_nat_unchanged hs5 hlt (fun j hj hP => (hd j hj).2 (by omega)),
      hbm35.readVal_nat_unchanged hs3 hlt (fun j hj hP => (hd j hj).2 (by omega)),
      hfr.readVal_st hsb0 hlt (fun j hj hP => (hd j hj).1 hP)]
  have hsymm : readField? prog.tags m6 (.ptr dw.stBid 0) "internal_state" "sym_buf" =
      some (.ptr dw.pbufBid (Int64.ofNat lbS)) := (hF6 "sym_buf" (by decide)).trans rsym
  rw [hsymm] at hsymbF
  simp only [Option.some.injEq, Val.ptr.injEq] at hsymbF
  obtain ⟨epbuf, elbB⟩ := hsymbF
  rw [← epbuf] at hpb htbm hby
  have elb1 : litBufF = lbS := by
    have := Option.some.inj ((hlbF.symm.trans (hN6 "lit_bufsize" (by decide))).trans rlb)
    exact this
  have elb2 : litBuf = lbS := Option.some.inj (hlb.symm.trans (hlbF.trans (by rw [elb1])))
  subst litBufF
  subst lbS
  obtain ⟨hsn32, hsnm⟩ := dbS2h_rv_of_nat hok (by deflate_schema_field_tac) r7
  obtain ⟨hsn32', hsn6v⟩ := dbS2h_rv_of_nat hok (by deflate_schema_field_tac) hsnF
  have esn : snS = sn := by
    have h1 := RV6 5900 (.int .u32) (by omega) (fun j hj => by
      rw [sizeofTy_int] at hj; dsimp only [IntKind.bytes, IntKind.bits] at hj; exact ⟨by omega, by omega⟩)
    rw [hsnm] at h1
    exact dbS2h_rf_u32 hsn32 hsn32' h1 hsn6v
  rw [esn] at r7 pb7
  have ese : seS = se := Option.some.inj (r8.symm.trans ((hN6 "sym_end" (by decide)).symm.trans hseF))
  rw [ese] at r8 kk4
  obtain ⟨hss32, hss6v⟩ := dbS2h_rv_of_nat hok (by deflate_schema_field_tac) hssF
  have ess : ss6 = ss := dbS2h_rf_u32 hss32 (dbS2h_rv_of_nat hok (by deflate_schema_field_tac) q5).1 hss6v hss6rv
  subst ss6
  obtain ⟨hlk32', hlk6v⟩ := dbS2h_rv_of_nat hok (by deflate_schema_field_tac) hlkF
  have elk : look6 = look := dbS2h_rf_u32 hlk32' hlk32 hlk6v hlk6rv
  subst look6
  -- `match_available = 1` at `m`
  have hma6' : readField? prog.tags m6 (.ptr dw.stBid 0) "internal_state" "match_available" =
      readField? prog.tags m (.ptr dw.stBid 0) "internal_state" "match_available" := hF6 _ (by decide)
  have hma_m : maS = 1 := by
    have h2 : readIntField? prog.tags m (.ptr dw.stBid 0) "internal_state" "match_available" = some ma6.toInt := by
      unfold readIntField?; rw [← hma6', hma6f]; rfl
    have e := Option.some.inj (q4.symm.trans h2)
    rcases x7 with h0 | h0
    · subst h0
      exact absurd (BitVec.eq_of_toInt_eq (by rw [← e]; rfl)) hma
    · exact h0
  subst hma_m
  -- the state block along the chain
  obtain ⟨s6', hs6', hm6, _⟩ := hbm56.blkRel s5 hs5
  obtain ⟨s4, hs4, hm4, _⟩ := htbm.blk1Rel s6' hs6'
  obtain ⟨s7, hs7, hm7, _⟩ := hbm7.blkRel s4 hs4
  have hmS : BlockMetaEq sblk0 s7 := hm3.trans (hm5.trans (hm6.trans (hm4.trans hm7)))
  have hcc : ccv.toNat < 256 := ccv.isLt
  have hF7 : ∀ fld, fld ∉ dbS2_L10 →
      readField? prog.tags m7 (.ptr dw.stBid 0) "internal_state" fld =
        readField? prog.tags m (.ptr dw.stBid 0) "internal_state" fld := by
    intro fld hnf
    rw [hbm7.readField?_unchanged hok hcs hs4
        (dbS2_untouched10 hnf (fun i => (172 ≤ i ∧ i < 176) ∨ (180 ≤ i ∧ i < 184)) (fun i h => by omega)),
      htbm.readField?1_unchanged hok hcs hs6'
        (dbS2_untouched10 hnf (fun i => (5900 ≤ i ∧ i < 5904) ∨ (212 + 4 * ccv.toNat ≤ i ∧ i < 212 + 4 * ccv.toNat + 2))
          (fun i h => by omega)), hF6 fld hnf]
  have RV7 : ∀ (off : Nat) (ty : CTy), off < 2 ^ 63 →
      (∀ j < sizeofTy prog.tags ty, ¬ (128 ≤ off + j ∧ off + j < 132) ∧ ¬ (160 ≤ off + j ∧ off + j < 188) ∧
        ¬ (5900 ≤ off + j ∧ off + j < 5904) ∧ ¬ (212 + 4 * ccv.toNat ≤ off + j ∧ off + j < 212 + 4 * ccv.toNat + 2)) →
      Sem.readVal prog.tags m7 dw.stBid (Int64.ofNat off) ty = Sem.readVal prog.tags m dw.stBid (Int64.ofNat off) ty := by
    intro off ty hlt hd
    rw [hbm7.readVal_nat_unchanged hs4 hlt (fun j hj hP => (hd j hj).2.1 (by omega)),
      htbm.readVal1_nat_unchanged hs6' hlt (fun j hj hP => by
        rcases hP with hP | hP
        · exact (hd j hj).2.2.1 hP
        · exact (hd j hj).2.2.2 hP),
      RV6 off ty hlt (fun j hj => ⟨(hd j hj).1, (hd j hj).2.1⟩)]
  have T47 : ∀ (off : Nat) (ty : CTy), off < 2 ^ 63 →
      (∀ j < sizeofTy prog.tags ty, ¬ (172 ≤ off + j ∧ off + j < 176) ∧ ¬ (180 ≤ off + j ∧ off + j < 184)) →
      Sem.readVal prog.tags m7 dw.stBid (Int64.ofNat off) ty = Sem.readVal prog.tags m4 dw.stBid (Int64.ofNat off) ty :=
    fun off ty hlt hd => hbm7.readVal_nat_unchanged hs4 hlt (fun j hj hP => by
      rcases hP with hP | hP
      · exact (hd j hj).1 hP
      · exact (hd j hj).2 hP)
  have T67 : ∀ (off : Nat) (ty : CTy), off < 2 ^ 63 →
      (∀ j < sizeofTy prog.tags ty, ¬ (172 ≤ off + j ∧ off + j < 176) ∧ ¬ (180 ≤ off + j ∧ off + j < 184) ∧
        ¬ (5900 ≤ off + j ∧ off + j < 5904) ∧ ¬ (212 ≤ off + j ∧ off + j < 2504)) →
      Sem.readVal prog.tags m7 dw.stBid (Int64.ofNat off) ty = Sem.readVal prog.tags m6 dw.stBid (Int64.ofNat off) ty := by
    intro off ty hlt hd
    rw [T47 off ty hlt (fun j hj => ⟨(hd j hj).1, (hd j hj).2.1⟩),
      htbm.readVal1_nat_unchanged hs6' hlt (fun j hj hP => by
        rcases hP with hP | hP
        · exact (hd j hj).2.2.1 hP
        · exact (hd j hj).2.2.2 ⟨by omega, by omega⟩)]
  have hsz : sizeofTy prog.tags (.int .u32) = 4 := by rw [sizeofTy_int]; rfl
  have hsz16 : sizeofTy prog.tags (.int .u16) = 2 := by rw [sizeofTy_int]; rfl
  -- the fields at `m7`
  have hws16 : wsize ≤ 32768 := by
    have : 2 ^ wbits ≤ 2 ^ 15 := Nat.pow_le_pow_right (by decide) wb2
    omega
  have hss7 : readNatField? prog.tags m7 (.ptr dw.stBid 0) "internal_state" "strstart" = some (ss + 1) :=
    dbS2h_u32 hok (by deflate_schema_field_tac) hrd172 (by omega)
  have hlk7 : readNatField? prog.tags m7 (.ptr dw.stBid 0) "internal_state" "lookahead" = some (look - 1) :=
    dbS2h_u32 hok (by deflate_schema_field_tac) hrd180 (by omega)
  have hsn7 : readNatField? prog.tags m7 (.ptr dw.stBid 0) "internal_state" "sym_next" = some (sn + 3) := by
    refine dbS2h_u32 hok (by deflate_schema_field_tac) ?_ (by omega)
    rw [T47 5900 _ (by omega) (fun j hj => by rw [hsz] at hj; omega)]; exact hsn4
  have hml7 : readNatField? prog.tags m7 (.ptr dw.stBid 0) "internal_state" "match_length" = some ml6 := by
    refine dbS2h_u32 hok (by deflate_schema_field_tac) ?_ (by omega)
    rw [T67 160 _ (by omega) (fun j hj => by rw [hsz] at hj; omega)]; exact hrd160
  have hpl7 : readNatField? prog.tags m7 (.ptr dw.stBid 0) "internal_state" "prev_length" = some ml := by
    refine dbS2h_u32 hok (by deflate_schema_field_tac) ?_ (by omega)
    rw [T67 184 _ (by omega) (fun j hj => by rw [hsz] at hj; omega),
      hbm56.readVal_nat_unchanged (off := 184) (ty := .int .u32) hs5 (by omega) (fun j hj hP => by
        rw [hsz] at hj; omega)]
    exact hrd184
  have hms32 : ms < 2 ^ 32 := (dbS2h_rv_of_nat hok (by deflate_schema_field_tac) hmsC).1
  have hpm7 : readNatField? prog.tags m7 (.ptr dw.stBid 0) "internal_state" "prev_match" = some ms := by
    refine dbS2h_ipos hok ?_ hms32
    rw [T67 164 _ (by omega) (fun j hj => by rw [hsz] at hj; omega),
      hbm56.readVal_nat_unchanged (off := 164) (ty := .int .u32) hs5 (by omega) (fun j hj hP => by
        rw [hsz] at hj; omega)]
    exact hrd164
  have hms6' : Sem.readVal prog.tags m6 dw.stBid (Int64.ofNat 176) (.int .u32) =
      some (.int .u32 (BitVec.ofNat 32 (ms6 % 2 ^ 32))) := by
    rw [hms6, show BitVec.ofNat 32 (ms6 % 2 ^ 32) = BitVec.ofNat 32 ms6 from by
      apply BitVec.eq_of_toNat_eq; simp]
  have hms7 : readNatField? prog.tags m7 (.ptr dw.stBid 0) "internal_state" "match_start" = some (ms6 % 2 ^ 32) := by
    refine dbS2h_u32 hok (by deflate_schema_field_tac) ?_ (Nat.mod_lt _ (by decide))
    rw [T67 176 _ (by omega) (fun j hj => by rw [hsz] at hj; omega)]; exact hms6'
  have hma7 : readIntField? prog.tags m7 (.ptr dw.stBid 0) "internal_state" "match_available" = some 1 := by
    unfold readIntField?; rw [hF7 _ (by decide)]; exact q4
  -- `ins_h`, `head` / `prev` at `m7`
  have hih7 : readNatField? prog.tags m7 (.ptr dw.stBid 0) "internal_state" "ins_h" = some ih3 := by
    obtain ⟨hih32, hih_t⟩ := dbS2h_rv_of_nat hok (by deflate_schema_field_tac) hih3
    refine dbS2h_u32 hok (by deflate_schema_field_tac) ?_ hih32
    rw [T67 128 _ (by omega) (fun j hj => by rw [hsz] at hj; omega),
      hbm56.readVal_nat_unchanged (off := 128) (ty := .int .u32) hs5 (by omega) (fun j hj hP => by
        rw [hsz] at hj; omega),
      hbm35.readVal_nat_unchanged (off := 128) (ty := .int .u32) hs3 (by omega) (fun j hj hP => by
        rw [hsz] at hj; omega)]
    exact hih_t
  have hnd := hinv.1.1
  simp only [DeflateWitness.ownedList, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
    not_or] at hnd
  have hne_sp : dw.stBid ≠ dw.prevBid := hnd.1.2.1
  have hne_sh : dw.stBid ≠ dw.headBid := hnd.1.2.2.1
  have hne_sP : dw.stBid ≠ dw.pbufBid := hnd.1.2.2.2
  have hne_hP : dw.headBid ≠ dw.pbufBid := hnd.2.2.2.1
  have hne_pP : dw.prevBid ≠ dw.pbufBid := hnd.2.2.1.2
  have e73 : ∀ b, b ≠ dw.stBid → b ≠ dw.pbufBid → m7.blocks b = m3.blocks b := fun b h1 h2 =>
    (hbm7.otherEq b h1).trans ((htbm.otherEq b h1 h2).trans ((hbm56.otherEq b h1).trans (hbm35.otherEq b h1)))
  have eh7 := e73 _ (Ne.symm hne_sh) hne_hP
  have ep7 := e73 _ (Ne.symm hne_sp) hne_pP
  have hpb6m : m6.blocks dw.pbufBid = m.blocks dw.pbufBid :=
    (hbm56.otherEq _ (Ne.symm hne_sP)).trans ((hbm35.otherEq _ (Ne.symm hne_sP)).trans
      (hfr.1 _ (Ne.symm hne_sP) (Ne.symm hne_hP) (Ne.symm hne_pP)))
  obtain ⟨pblk4, hpb4, hpme4, hpby4⟩ := htbm.blk2Rel pblk0 hpb
  have epbk : pblook = pblk0 := Option.some.inj (pb1.symm.trans (hpb6m.symm.trans hpb))
  rw [epbk] at pb7
  have hpb7 : m7.blocks dw.pbufBid = some pblk4 := (hbm7.otherEq _ (Ne.symm hne_sP)).trans hpb4
  have hb4 := hby pblk4 hpb4
  -- the symbol-tree invariant at `m7`
  have hsym_inv : DeflateSymTreeInv prog.tags m dw := hinv.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hsym_inv' := hsym_inv
  dsimp only [DeflateSymTreeInv] at hsym_inv'
  rcases hsym_inv' with ⟨lb_s, sn_s, _, _, pb_s, hlb_s, hsn_s, hol, hsl, hpb_s, hol0, hsl0, hsn_mod, _, hlt_m, _, _⟩
  rw [rlb, Option.some.injEq] at hlb_s; subst hlb_s; rw [r7, Option.some.injEq] at hsn_s; subst hsn_s
  rw [← hpb6m, hpb, Option.some.injEq] at hpb_s; subst hpb_s
  subst hol0 hsl0
  have hnE : ∀ fld, fld ∉ dbS2_L10 →
      readNatField? prog.tags m7 (.ptr dw.stBid 0) "internal_state" fld =
        readNatField? prog.tags m (.ptr dw.stBid 0) "internal_state" fld :=
    fun fld hf => by unfold readNatField?; rw [hF7 fld hf]
  have hu16 : ∀ (P : Nat → Prop) off, (∀ j < 2, ¬ P (off + j)) → ∀ j < sizeofTy prog.tags (.int .u16), ¬ P (off + j) := by
    intro P off hd j hj; rw [hsz16] at hj; exact hd j hj
  have hlslotm : Sem.readVal prog.tags m dw.stBid (Int64.ofNat (212 + 4 * ccv.toNat)) (.int .u16) =
      some (.int .u16 (BitVec.ofNat 16 (symLtreeFreq pblk0 litBuf (sn / 3) ccv.toNat))) := hlt_m _ (by omega)
  have hlslot7 : Sem.readVal prog.tags m7 dw.stBid (Int64.ofNat (212 + 4 * ccv.toNat)) (.int .u16) =
      some (.int .u16 (BitVec.ofNat 16 (symLtreeFreq pblk0 litBuf (sn / 3) ccv.toNat + 1))) := by
    rw [T47 _ _ (by omega) (fun j hj => by rw [hsz16] at hj; omega)]; simpa using hfr4
  have hsym7 : DeflateSymTreeInv prog.tags m7 dw := by
    refine deflateSymTreeInv_tally_lit (lc := UInt8.ofNat ccv.toNat) hsym_inv rlb r7 (hpb6m.symm.trans hpb)
      ((hnE _ (by decide)).trans rlb) hsn7 ((hnE _ (by decide)).trans hol) ((hnE _ (by decide)).trans hsl) hpb7
      (fun j hj => hpby4 _ (by omega)) (by simpa using hb4.1) (by simpa using hb4.2.1) hb4.2.2
      (fun i hi hne' => RV7 _ _ (by omega) (fun j hj => by
        rw [hsz16] at hj
        have : (UInt8.ofNat ccv.toNat).toNat = ccv.toNat := uint8_ofNat_toNat_bl hcc
        rw [this] at hne'
        refine ⟨by omega, by omega, by omega, by omega⟩))
      (fun v hv => by
        have : (UInt8.ofNat ccv.toNat).toNat = ccv.toNat := uint8_ofNat_toNat_bl hcc
        rw [this] at hv ⊢
        rw [hlslotm] at hv
        have hv2 := eq_of_heq (Val.int.inj (Option.some.inj hv)).2
        subst hv2
        rw [hlslot7, bv16_ofNat_succ])
      (fun i hi => RV7 _ _ (by omega) (fun j hj => by rw [hsz16] at hj; exact ⟨by omega, by omega, by omega, by omega⟩))
      (fun i hi => RV7 _ _ (by omega) (fun j hj => by rw [hsz16] at hj; exact ⟨by omega, by omega, by omega, by omega⟩))
  -- the core and full invariant at `m7`
  have hsb' := hsbo
  simp only [DeflateWitness.ownedList, List.mem_cons, List.not_mem_nil, or_false, not_or] at hsb'
  have hother : ∀ b, b ≠ dw.stBid → b ≠ dw.pbufBid → b ≠ dw.headBid → b ≠ dw.prevBid →
      m7.blocks b = m.blocks b := fun b h1 h2 h3' h4 => by rw [e73 b h1 h2, hfr.1 b h1 h3' h4]
  have hroom3 : sn + 3 ≤ se := hx.2.1 sn se r7 r8
  have hdiff : ∀ bks, readIntField? prog.tags m (.ptr dw.stBid 0) "internal_state" "block_start" = some bks →
      ((ss + 1 : Nat) : Int) - bks ≤ 2 ^ 30 := by
    intro bks hb
    obtain ⟨ma, hm', _, _, hI2⟩ := hx.2.2.1 ss bks sn se hss hb r7 r8
    have ema := Option.some.inj (q4.symm.trans hm')
    subst ema
    push_cast; omega
  obtain ⟨hblk3, hhb3, hhme3⟩ := hhdB3 hblkS hmbS
  obtain ⟨pblkM, hpbM, _, _, _, _⟩ := hpbR
  obtain ⟨pblk3, hpb3, hpme3⟩ := hprvB3 pblkM hpbM
  obtain ⟨d0v, hd0v⟩ : ∃ v : BitVec 16, Sem.readVal prog.tags m7 dw.stBid (Int64.ofNat (2504 + 4 * 0)) (.int .u16) =
      some (.int .u16 v) := by
    rcases hsym7 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hdt7, _⟩
    exact ⟨_, hdt7 0 (by decide)⟩
  have hcore : DeflateStateInvCore prog.tags gEnv m7 (.ptr sb soff) dw := by
    refine dbS2_coreEmitMa (k := 1) (lc := ccv.toNat) (dc := 0) hinv.1
      (hother sb hsb'.1 hsb'.2.2.2.2 hsb'.2.2.2.1 hsb'.2.2.1)
      (hother _ (Ne.symm hnd.1.1) hnd.2.1.2.2 hnd.2.1.2.1 hnd.2.1.1)
      (fun pblk' hp' => by
        rw [hpbM, Option.some.injEq] at hp'; subst hp'
        exact ⟨pblk3, ep7.trans hpb3, hpme3⟩)
      (fun hblk' hh' => by
        rw [hmbS, Option.some.injEq] at hh'; subst hh'
        exact ⟨hblk3, eh7.trans hhb3, hhme3⟩)
      (fun ws hws => by
        have e := Option.some.inj (rws.symm.trans hws); subst e
        exact hnp3.congr_block ep7)
      ⟨s7, hs7, hmS.2.2.2.1.trans hk0, hmS.2.2.1.trans hrw0, by rw [hmS.1]; exact hsz0,
        by rw [hmS.2.1]; exact hal0⟩
      hF7 hml hml7 hml6_258 hms7 hpm7 hpl7 hml258
      (fun ma ws hma' hws' hc => by
        obtain ⟨_, h3'⟩ := hc
        have hlt' : ml < ml6 := Nat.lt_of_not_le (fun hle => hnp ⟨Nat.le_trans h3' hle, hle⟩)
        have := hLD ms6 hms6 h3' hlt' ws hws'
        simpa [show BitVec.ofNat 32 (ms6 % 2 ^ 32) = BitVec.ofNat 32 ms6 from by
          apply BitVec.eq_of_toNat_eq; simp] using this)
      hlk hlk7 hss hss7 r7 hsn7 r8 hroom3 (by omega) hdiff
      hlvl hlvl0 hpend (fun pblk hp => ?_) (by omega)
      (fun off h1 h2 ty hsz' => RV7 off ty (by omega) (fun j hj => ⟨by omega, by omega, by omega, by omega⟩))
      (fun i hi hne' => RV7 _ _ (by omega) (fun j hj => by rw [hsz16] at hj; exact ⟨by omega, by omega, by omega, by omega⟩))
      (fun i hi => RV7 _ _ (by omega) (fun j hj => by rw [hsz16] at hj; exact ⟨by omega, by omega, by omega, by omega⟩))
      ⟨_, hlslot7⟩ (by decide)
      (fun i hi hne' => RV7 _ _ (by omega) (fun j hj => by rw [hsz16] at hj; exact ⟨by omega, by omega, by omega, by omega⟩))
      (fun i hi => RV7 _ _ (by omega) (fun j hj => by rw [hsz16] at hj; exact ⟨by omega, by omega, by omega, by omega⟩))
      ⟨d0v, by simpa using hd0v⟩ hsym7 (ih' := ih3)
      (fun hs' hhs' => by have e := Option.some.inj (f3.symm.trans hhs'); subst e; exact hihlt) hih7
      (fun hs' ws' hhs' hws' => by
        have e1 := Option.some.inj (f3.symm.trans hhs'); have e2 := Option.some.inj (rws.symm.trans hws')
        subst e1 e2
        exact dbD4_HG.congr eh7 ep7 hHG3)
    rw [← hpb6m, hpb, Option.some.injEq] at hp; subst hp
    refine ⟨pblk4, hpb7, hpme4.2.2.2.1, hpme4.2.2.1, hpme4.1, hpme4.2.1, fun lb hlb' j hj => ?_⟩
    have elb : lb = litBuf := Option.some.inj (hlb'.symm.trans rlb)
    subst elb
    by_cases hjs : j < sn
    · rw [hpby4 _ (by omega)]; exact pb7 j hjs
    · by_cases hj0 : j = sn
      · subst hj0; exact ⟨_, hb4.1⟩
      · by_cases hj1 : j = sn + 1
        · subst hj1; exact ⟨_, by rw [← Nat.add_assoc]; exact hb4.2.1⟩
        · have hj2 : j = sn + 2 := by omega
          subst hj2; exact ⟨_, by rw [← Nat.add_assoc]; exact hb4.2.2⟩
  have hrest : DeflateStateRestExtra prog.tags m7 dw :=
    dbS2_restEmitMa (k := 1) hinv.2 hF7 q13
      (fun hs' hhs' i hi => by
        have e := Option.some.inj (f3.symm.trans hhs'); subst e
        obtain ⟨x, hrx, hx1, hx2⟩ := hhd3 i hi
        refine ⟨x, by rw [readVal_eq_of_blocks_eq prog.tags eh7]; exact hrx, ?_⟩
        rcases hx1 with h0 | h0
        · exact Or.inl h0
        · rcases hx2 with h0' | h0'
          · exact Or.inl h0'
          · exact Or.inr ⟨h0, h0'⟩)
      (by omega) hml hml7 (fun h3' => by have := hml6look h3'; omega) hlk hlk7 hss hss7 q4 hlvl hlvl0 hlf
  have hinv7 : DeflateStateInv prog.tags gEnv m7 (.ptr sb soff) dw := ⟨hcore, hrest⟩
  -- the arm's `LocalEffect` and `LibGlobalsOk`
  obtain ⟨_, hhbk, hhk0, _⟩ := hinv.1.owned_heap dw.headBid (by simp [DeflateWitness.ownedList])
  obtain ⟨_, hpvk, hpvk0, _⟩ := hinv.1.owned_heap dw.prevBid (by simp [DeflateWitness.ownedList])
  obtain ⟨_, hpbk, hpk0, _⟩ := hinv.1.owned_heap dw.pbufBid (by simp [DeflateWitness.ownedList])
  have heff7 : LocalEffect m m7 os os []
      (fun b => b = dw.stBid ∨ b = dw.pbufBid ∨ b = dw.headBid ∨ b = dw.prevBid) (fun _ => False) (fun _ => False) := by
    refine dbS2_localEffect_of ?_ (fun b hb => ?_) (fun b blk hA hb => ?_) (fun b hA => ?_)
    · exact Nat.le_trans heff3.1 (Nat.le_trans hbm35.nextLe (Nat.le_trans hbm56.nextLe (Nat.le_trans htbm.nextLe
        hbm7.nextLe)))
    · simp only [not_or] at hb
      obtain ⟨h1, h2, h3', h4⟩ := hb
      exact hother b h1 h2 h3' h4
    · rcases hA with rfl | rfl | rfl | rfl
      · rw [hsb0, Option.some.injEq] at hb; subst hb; exact ⟨s7, hs7, hmS⟩
      · rw [← hpb6m, hpb, Option.some.injEq] at hb; subst hb; exact ⟨pblk4, hpb7, hpme4⟩
      · rw [hmbS, Option.some.injEq] at hb; subst hb; exact ⟨hblk3, eh7.trans hhb3, hhme3⟩
      · rw [hpbM, Option.some.injEq] at hb; subst hb; exact ⟨pblk3, ep7.trans hpb3, hpme3⟩
    · rcases hA with rfl | rfl | rfl | rfl
      · rw [hsb0]; rfl
      · rw [hpbk]; rfl
      · rw [hmbS]; rfl
      · rw [hpbM]; rfl
  have hlib7 : LibGlobalsOk prog gEnv m0 os0 m7 os := by
    refine LocalEffect.to_libGlobalsOk hlibm heff7
      (fun x hm0x hne' => ⟨fun ht => touchesBlock_nil x ht, ?_, fun hf => hf⟩)
    rcases Option.isSome_iff_exists.mp hm0x with ⟨blk0, hblk0⟩
    have hro0 := hlibm.2.1.1 x blk0 hblk0 hne'
    have hinit := (hlibm.2.2.roGlobals x hm0x hne').trans hblk0
    rintro (e | e | e | e) <;> subst e
    · rw [hsb0, Option.some.injEq] at hinit; subst hinit; rw [hk0] at hro0; cases hro0.2
    · rw [hpbk, Option.some.injEq] at hinit; subst hinit; rw [hpk0] at hro0; cases hro0.2
    · rw [hhbk, Option.some.injEq] at hinit; subst hinit; rw [hhk0] at hro0; cases hro0.2
    · rw [hpvk, Option.some.injEq] at hinit; subst hinit; rw [hpvk0] at hro0; cases hro0.2
  -- the step and the slow precondition
  have hse3 : se % 3 = 0 := by rw [kk4]; exact Nat.mul_mod_left _ _
  have hroom6 : sn + 6 ≤ se := dbS2h_room hsn_mod hse3 hroom3 hroom
  obtain ⟨hstep, hpre7⟩ := dbS2_stepPreMa (k := 1) hspre0 hlib7
    (fun sb' soff' dw' hst' hinv' => by
      have := deflateWitness_eq_of_inv hinv hinv' hst'.symm; subst this; exact heff7)
    (fun sb' soff' dw' hst' hinv' => by
      have := deflateWitness_eq_of_inv hinv hinv' hst'.symm; subst this
      have es := hinv.1.2.2.2.2.2.2.2.1.symm.trans hinv'.1.2.2.2.2.2.2.2.1
      simp only [Option.some.injEq, Val.ptr.injEq] at es
      obtain ⟨rfl, rfl⟩ := es
      exact hinv7)
    hF7 hlk hlk7 hss hss7 r7 hsn7 r8 (by decide) (by omega) (by decide) q4 q8
    (fun pl ml' hpl' hml' h3' => by
      have e1 := Option.some.inj (hpl7.symm.trans hpl'); have e2 := Option.some.inj (hml7.symm.trans hml')
      subst e1 e2; exact Nat.lt_of_not_le (fun hle => hnp ⟨h3', hle⟩)) hroom6
  exact ⟨hstep, hpre7, look - 1, hlk7, by omega⟩

end Zlib.Proof

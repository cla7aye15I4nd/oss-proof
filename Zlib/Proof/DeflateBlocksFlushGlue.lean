import Zlib.Proof.DeflateBlocksHuffClosed
import Zlib.Proof.DeflateBlocksFlushStep
import Zlib.Proof.DeflateBlocksReturn

/-!
# Semantic discharge of `FlushBlockObl` (`Zlib.Proof.DeflateBlocksFlushGlue`)

From the block precondition `dbA1_FastPreO` (with `sym_next > 0` and `last_flush ≠ -2`) the
`FLUSH_BLOCK(s, last)` obligations hold, given the three continuation facts in terms of
`DeflateBlockStep`.
-/

namespace Zlib.Proof

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate
open Zlib.Proof.TreesCore Zlib.Proof.TreesBuild

set_option maxRecDepth 200000
set_option maxHeartbeats 1600000

theorem blockStart_fields_disjoint :
    internalStateSchema.fields.all (fun f =>
      decide (f.name = "block_start") || decide (f.off + f.sz ≤ 152) || decide (160 ≤ f.off)) = true := by
  decide

theorem blockStart_field_untouched {fld : String} (hnf : fld ≠ "block_start") :
    ∀ fd ∈ internalStateSchema.fields, fd.name = fld → ∀ j < fd.sz, ¬ (152 ≤ fd.off + j ∧ fd.off + j < 152 + 8) := by
  intro fd hmem hname j hj hmod
  subst hname
  have := List.all_eq_true.mp blockStart_fields_disjoint fd hmem
  simp only [Bool.or_eq_true, decide_eq_true_eq] at this
  rcases this with (h | h) | h
  · exact hnf h
  all_goals omega

theorem readIntField?_of_readVal_i64_fb {tags : TypeEnv} {m : Mem} {b : BlockId} {fld : String}
    {fd : FieldDesc} {z : Int}
    (hok : StructLayoutOK tags internalStateSchema)
    (hf : internalStateSchema.field? fld = some fd)
    (hfty : fd.ty = .int .i64)
    (hrv : Sem.readVal tags m b (Int64.ofNat fd.off) (.int .i64) = some (.int .i64 (BitVec.ofInt 64 z)))
    (h1 : -2 ^ 63 ≤ z) (h2 : z < 2 ^ 63) :
    readIntField? tags m (.ptr b 0) "internal_state" fld = some z := by
  have hfl := hok.fieldLayoutSome fd (StructSchema.field?_mem hf).1
  rw [(StructSchema.field?_mem hf).2] at hfl
  unfold readIntField? readField?
  rw [show CTy.structTy "internal_state" = internalStateSchema.ty from rfl, hfl]
  simp only [bind, Option.bind, i64_ofInt_zero_add_bl, hfty]
  rw [hrv]
  dsimp only
  exact congrArg some (i64_val_fb h1 h2)

theorem readField?_int_exists_fb {tags : TypeEnv} {m : Mem} {b : BlockId} {off : Int64}
    {schema : StructSchema} {stTag fld : String} {fd : FieldDesc} {k : IntKind} {v : Val}
    (hok : StructLayoutOK tags schema) (hty : schema.ty = .structTy stTag)
    (hf : schema.field? fld = some fd) (hfty : fd.ty.unqual = .int k)
    (hrf : readField? tags m (.ptr b off) stTag fld = some v) :
    ∃ bv, readField? tags m (.ptr b off) stTag fld = some (.int k bv) := by
  have hrd := readVal_of_readField?_schema hok hty hf hrf
  obtain ⟨bv, rfl⟩ := readVal_int_inv_unqual_fb hfty hrd
  exact ⟨bv, hrf⟩

theorem readField?_some_of_nat_fb {tags : TypeEnv} {m : Mem} {p : Val} {st fld : String} {n : Nat}
    (h : readNatField? tags m p st fld = some n) : ∃ v, readField? tags m p st fld = some v := by
  unfold readNatField? at h
  cases hr : readField? tags m p st fld with
  | none => rw [hr] at h; cases h
  | some v => exact ⟨v, rfl⟩

theorem readField?_some_of_int_fb {tags : TypeEnv} {m : Mem} {p : Val} {st fld : String} {n : Int}
    (h : readIntField? tags m p st fld = some n) : ∃ v, readField? tags m p st fld = some v := by
  unfold readIntField? at h
  cases hr : readField? tags m p st fld with
  | none => rw [hr] at h; cases h
  | some v => exact ⟨v, rfl⟩

theorem dbN2_flushBlockObl_of_fastPre {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) {K : ContPost}
    {r : RegEnv} {m : Mem} {os : OSState} {stBid : BlockId} {flush : BitVec IntKind.i32.bits}
    {lastV : Int} {sn : Nat}
    (hs_r : r.lookup "s" = some (.ptr stBid 0, huffSPtrTy))
    (hreg1 : r.lookup "_tr_flush_block" = none) (hreg2 : r.lookup "flush_pending" = none)
    (hreg3 : r.lookup "need_more" = none) (hreg4 : r.lookup "finish_started" = none)
    (hlast : lastV = 0 ∨ lastV = 1)
    (hp : dbA1_FastPreO prog gEnv m0 os0 m os [.ptr stBid 0, .int .i32 flush])
    (hsn : readNatField? prog.tags m (.ptr stBid 0) "internal_state" "sym_next" = some sn) (hsn0 : 0 < sn)
    (hlf : dbA2_LF prog.tags m stBid)
    (hN : ∀ m3, DeflateBlockStep prog gEnv m0 os0 m os [.ptr stBid 0, .int .i32 flush] m3 →
      DeflateFastPre2 prog gEnv m0 os0 m3 os [.ptr stBid 0, .int .i32 flush] →
      readNatField? prog.tags m3 (.ptr stBid 0) "internal_state" "lookahead" =
        readNatField? prog.tags m (.ptr stBid 0) "internal_state" "lookahead" →
      readNatField? prog.tags m3 (.ptr stBid 0) "internal_state" "sym_next" = some 0 →
      dbN2_Fin prog.tags m3 stBid →
      K.normal { regs := r, stack := [], mem := m3, os := os })
    (hR0 : ∀ m3, DeflateBlockStep prog gEnv m0 os0 m os [.ptr stBid 0, .int .i32 flush] m3 →
      (∃ sb soff, readField? prog.tags m3 (.ptr stBid 0) "internal_state" "strm" = some (.ptr sb soff) ∧
        readNatField? prog.tags m3 (.ptr sb soff) "z_stream_s" "avail_out" = some 0) →
      lastV = 0 → (∀ dw : DeflateWitness, dw.stBid = stBid → dbN1_RestSlackO prog.tags m3 dw) → K.onReturn (.int .u32 0) m3 os)
    (hR2 : ∀ m3, DeflateBlockStep prog gEnv m0 os0 m os [.ptr stBid 0, .int .i32 flush] m3 →
      (∃ sb soff, readField? prog.tags m3 (.ptr stBid 0) "internal_state" "strm" = some (.ptr sb soff) ∧
        readNatField? prog.tags m3 (.ptr sb soff) "z_stream_s" "avail_out" = some 0) →
      lastV = 1 → (∀ dw : DeflateWitness, dw.stBid = stBid → dbN1_RestSlackO prog.tags m3 dw) → dbN2_Fin prog.tags m3 stBid → K.onReturn (.int .u32 2) m3 os)
    (hN0 : ∀ m3, DeflateBlockStep prog gEnv m0 os0 m os [.ptr stBid 0, .int .i32 flush] m3 →
      (∃ sb soff, readField? prog.tags m3 (.ptr stBid 0) "internal_state" "strm" = some (.ptr sb soff) ∧
        readNatField? prog.tags m3 (.ptr sb soff) "z_stream_s" "avail_out" = some 0) →
      lastV = 1 → readNatField? prog.tags m3 (.ptr stBid 0) "internal_state" "pending" = some 0 →
      readField? prog.tags m3 (.ptr stBid 0) "internal_state" "pending_out" =
        readField? prog.tags m3 (.ptr stBid 0) "internal_state" "pending_buf" →
      readNatField? prog.tags m3 (.ptr stBid 0) "internal_state" "sym_next" = some 0 →
      (∀ fld, fld ∈ (["lookahead", "match_available", "level"] : List String) →
        readField? prog.tags m3 (.ptr stBid 0) "internal_state" fld =
          readField? prog.tags m (.ptr stBid 0) "internal_state" fld) →
      (∀ dw : DeflateWitness, dw.stBid = stBid → dbN1_RestSlackO prog.tags m3 dw) → dbN2_Fin prog.tags m3 stBid → K.normal { regs := r, stack := [], mem := m3, os := os }) :
    FlushBlockObl prog gEnv m0 os0 K r m os stBid lastV := by
  have hok := internalStateLayoutOK_of_init h
  have hcs := internalStateSchemaComplete_of_init h
  have hp0 := hp
  rcases hp0 with ⟨⟨hlib, sPtr, flush', strmPtr, sb, soff, dw, nI, nO, aI, aO, hargs, hsp, hstrmp, _, _,
      htc, hinv, hstatus, hti, hto, hlvl_or, hpo, hpend, hsb, _, _, _, r_ni, r_ai, r_no, r_ao, _, hwr,
      hdisj, _⟩, sP2, fl2, lvl, hargs2, hlvl, hlvl0, hma⟩
  subst hsp hstrmp
  have hA : stBid = dw.stBid ∧ flush = flush' := by
    simp only [List.cons.injEq, Val.ptr.injEq, Val.int.injEq, heq_eq_eq, true_and, and_true] at hargs
    exact hargs
  obtain ⟨hA1, hA2⟩ := hA
  subst stBid flush'
  obtain ⟨rfl, -⟩ := List.cons.inj hargs2
  have hstrm := hinv.1.2.2.2.2.2.2.2.1
  have hdt : ∃ dt, readIntField? prog.tags m (.ptr sb soff) "z_stream_s" "data_type" = some dt := by
    rcases hlvl_or with ⟨l, hl, hl0⟩ | hd
    · rw [hlvl, Option.some.injEq] at hl; omega
    · exact hd
  have hacc : StreamAccumulatorsInit prog.tags m (.ptr sb soff) :=
    ⟨hti, hto, hinv.1.2.2.2.2.2.2.1, hdt⟩
  have hnd := hinv.1.1
  simp only [DeflateWitness.ownedList, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
    not_or] at hnd
  have hsb' := hsb
  simp only [DeflateWitness.ownedList, List.mem_cons, List.not_mem_nil, or_false, not_or] at hsb'
  rcases hinv.1.2.2.2.2.2.2.2.2.2.2.2.2.1 with ⟨wbits, wsize, wmask, winSize, w1, w2, w3, w4, w5, w6, w7, w8,
    w9, w10, w11, w12, w13, w14, w15, _hh,
    bsS, mlS, pmS, maS, ssS, msS, lkS, plS, mcS, mlzS, gmS, nmS, insS, slS, hwS, wblk,
    q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15,
    e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, wb, wbytes⟩
  obtain ⟨wblk', hwb', _, _, hwsz, _⟩ := w11
  rw [wb] at hwb'; cases hwb'
  have hpw : 2 ^ wbits ≤ 2 ^ 15 := Nat.pow_le_pow_right (by decide) w6
  refine ⟨hs_r, hreg1, hreg2, hreg3, hreg4, hlast, dw.winBid, bsS, ssS, q1, by omega, by omega, w10, q5,
    ⟨wblk, wb, fun _ => by omega⟩, fun bufPtr sl hbuf hsl => ?_⟩
  have hlastBV : (BitVec.ofInt 32 lastV).toInt = 0 ∨ (BitVec.ofInt 32 lastV).toInt = 1 := by
    rcases hlast with rfl | rfl
    · exact Or.inl (by decide)
    · exact Or.inr (by decide)
  refine ⟨flushBlock_trFlushBlockPre hlib hinv htc hsb hstatus hlvl hlvl0 hdt hpo hpend q5 q1 hsl hbuf hlastBV,
    fun m1 os1 hpost => ?_⟩
  have hos1 : os1 = os := hpost.1.2.1
  subst os1
  have hpost' := hpost
  rcases hpost' with ⟨⟨_, _, hlib1, sP1, bP1, sL1, lt1, strmP1, sb1, soff1, dw1, hargs1, hsp1, hstrm1, hinv1a,
    hinv1b, hacc1, hsn1, hint1, hzs1, hpres1, hfp1, hspp1, _⟩, _⟩
  subst hsp1 hstrm1
  have ed1 : dw.stBid = dw1.stBid := by
    have := (List.cons.inj hargs1).1; injection this
  have hdw1 : dw = dw1 := deflateWitness_eq_of_inv hinv hinv1a ed1
  subst dw1
  have es1' := hinv.1.2.2.2.2.2.2.2.1.symm.trans hinv1a.1.2.2.2.2.2.2.2.1
  simp only [Option.some.injEq, Val.ptr.injEq] at es1'
  obtain ⟨es11, es12⟩ := es1'
  subst sb1 soff1
  obtain ⟨sblk1, hsb1, hk1, hrw1, hsz1, hal1⟩ := hinv1b.1.2.1
  have hba1 : sblk1.baseAddr.toNat % 8 = 0 :=
    baseAddr_mod8_of_typedCell_internalState h hsb1 (DeflateStateInvCore.to_structAt_empty h hinv1b.1).toTypedCell
  have hI1 : ∀ fld, fld ∈ (["level", "last_flush", "match_available", "strstart"] : List String) →
      readField? prog.tags m1 (.ptr dw.stBid 0) "internal_state" fld =
        readField? prog.tags m (.ptr dw.stBid 0) "internal_state" fld := by
    intro fld hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl <;> exact hint1 _ (by decide)
  have hss1 : readNatField? prog.tags m1 (.ptr dw.stBid 0) "internal_state" "strstart" = some ssS := by
    unfold readNatField? at q5 ⊢; rw [hI1 _ (by simp)]; exact q5
  refine ⟨sblk1, sb, soff, hsb1, hrw1, hsz1, hba1, hss1, fun m2 hbm hrd => ?_⟩
  have hrf2 : ∀ fld, fld ≠ "block_start" →
      readField? prog.tags m2 (.ptr dw.stBid 0) "internal_state" fld =
        readField? prog.tags m1 (.ptr dw.stBid 0) "internal_state" fld :=
    fun fld hf => hbm.readField?_unchanged hok hcs hsb1 (blockStart_field_untouched hf)
  have hstrm2 : readField? prog.tags m2 (.ptr dw.stBid 0) "internal_state" "strm" = some (.ptr sb soff) :=
    (hrf2 "strm" (by decide)).trans ((hint1 "strm" (by decide)).trans hstrm)
  have hbs2 : readIntField? prog.tags m2 (.ptr dw.stBid 0) "internal_state" "block_start" = some (ssS : Int) :=
    readIntField?_of_readVal_i64_fb (fd := ⟨"block_start", 152, .int .i64, 8, 8⟩) hok rfl rfl hrd
      (by omega) (by omega)
  have hrv2 : ∀ (off : Nat), 212 ≤ off → off < 5968 → ∀ (ty : CTy),
      Sem.readVal prog.tags m2 dw.stBid (Int64.ofNat off) ty =
        Sem.readVal prog.tags m1 dw.stBid (Int64.ofNat off) ty :=
    fun off h1 h2 ty => hbm.readVal_nat_unchanged hsb1 (by omega) (fun j _ hP => by omega)
  obtain ⟨s2, hs2, hmeta2, _⟩ := hbm.blkRel sblk1 hsb1
  have hst2 : HeapRwBlock m2 dw.stBid 5968 8 :=
    ⟨s2, hs2, hmeta2.2.2.2.1.trans hk1, hmeta2.2.2.1.trans hrw1, by rw [hmeta2.1]; exact hsz1,
      by rw [hmeta2.2.1]; exact hal1⟩
  have hI1i : ∀ fld, fld ∈ (["level", "last_flush", "match_available", "strstart"] : List String) →
      readIntField? prog.tags m1 (.ptr dw.stBid 0) "internal_state" fld =
        readIntField? prog.tags m (.ptr dw.stBid 0) "internal_state" fld :=
    fun fld hm => by unfold readIntField?; rw [hI1 fld hm]
  have hinv2 : DeflateStateInv prog.tags gEnv m2 (.ptr sb soff) dw :=
    deflateStateInv_setBlockStart hinv1b (hbm.otherEq sb hsb'.1) (hbm.otherEq _ (fun e => hnd.1.1 e.symm))
      (hbm.otherEq _ (fun e => hnd.1.2.1 e.symm)) (hbm.otherEq _ (fun e => hnd.1.2.2.1 e.symm))
      (hbm.otherEq _ (fun e => hnd.1.2.2.2 e.symm)) hst2 hrf2 hrv2 hss1 hbs2
      ((hI1i _ (by simp)).trans hma) ((hI1i _ (by simp)).trans hlvl) hlvl0
      (by obtain ⟨⟨lf, hlf1, hlf2⟩, _⟩ := hlf; exact ⟨lf, (hI1i _ (by simp)).trans hlf1, hlf2⟩)
  have hlib2 : LibGlobalsOk prog gEnv m0 os0 m2 os := hbm.libGlobalsOk hsb1 hk1 hlib1
  have hfpre := flushBlock_flushPendingPre2 hinv htc hsb hacc r_no r_ao (Or.inr ⟨hwr, hdisj⟩) hpost hlib2 hinv2
    (fun b hb => hbm.otherEq b hb) hrf2
  refine ⟨hstrm2, hfpre, fun rv m3 os3 hfpp => ?_⟩
  have hos3 : os3 = os := hfpp.1.2.1
  subst os3
  have hrv3 : rv = .void := hfpp.1.1
  subst hrv3
  have heff12 : LocalEffect m1 m2 os os [] (fun b => b = dw.stBid) (fun _ => False) (fun _ => False) :=
    hbm.to_localEffect hsb1
  have hinv2' : ∀ dw' : DeflateWitness, dw'.stBid = dw.stBid → DeflateStateInv prog.tags gEnv m1 (.ptr sb soff) dw' →
      DeflateStateInv prog.tags gEnv m2 (.ptr sb soff) dw' := by
    intro dw' hst' hinv'
    have := deflateWitness_eq_of_inv hinv1b hinv' hst'.symm
    subst this; exact hinv2
  have hstep := flushBlock_step hp hstrm hsn hsn0 hpost heff12 hrf2 hinv2' hfpp
  have hfpp' := hfpp
  rcases hfpp' with ⟨⟨_, _, hlib3, strmP3, sb3, soff3, dw3, nO2, nO3, aO2, aO3, pd2, pd3, bv2, bv3, hargs3,
    hstrm3, hinv3a, hinv3b, hacc3, hzs3, hint3, r_no2, r_ao2, r_no3, r_ao3, _, r_pd3, _, _, _, _, hrest⟩, -⟩
  have e3 : strmP3 = .ptr sb soff := (List.cons.inj hargs3).1.symm
  subst e3
  simp only [Val.ptr.injEq] at hstrm3
  obtain ⟨e31, e32⟩ := hstrm3
  subst sb3 soff3
  have ed3 : dw.stBid = dw3.stBid := by
    have h1 := hinv2.1.2.2.1; have h2 := hinv3a.1.2.2.1
    rw [h1] at h2; simp only [Option.some.injEq, Val.ptr.injEq, and_true] at h2; exact h2
  have hdw3 : dw = dw3 := deflateWitness_eq_of_inv hinv2 hinv3a ed3
  subst dw3
  have hlk3 : readNatField? prog.tags m3 (.ptr dw.stBid 0) "internal_state" "lookahead" =
      readNatField? prog.tags m (.ptr dw.stBid 0) "internal_state" "lookahead" := by
    unfold readNatField?
    rw [hint3 "lookahead" (by decide), hrf2 "lookahead" (by decide), hint1 "lookahead" (by decide)]
  obtain ⟨_, _, _, pdS, _, _, _, _, _, _, _, _, _, _, _, _, _, rpd, _⟩ :=
    hinv3b.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨wrS, rwr, _⟩ := hinv3b.1.2.2.2.2.2.2.2.2.2.1
  have hpd3 := readField?_int_exists_fb (k := .u64) hok rfl (by deflate_schema_field_tac) rfl
    (readField?_some_of_nat_fb rpd).choose_spec
  have hwr3 := readField?_int_exists_fb (k := .i32) hok rfl (by deflate_schema_field_tac) rfl
    (readField?_some_of_int_fb rwr).choose_spec
  have hslk3 : ∀ dw' : DeflateWitness, dw'.stBid = dw.stBid → dbN1_RestSlackO prog.tags m3 dw' := by
    intro dw' he
    obtain ⟨hX, lv, hlv, hlv0⟩ := dbD1_flushBlock_extra hp hstrm hsn hpost heff12 hrf2 hinv2' hfpp q5 hbs2 hlf r_ao3
    exact dbD1_slack_of_extra hX he hlv hlv0
  have hfin3 : dbN2_Fin prog.tags m3 dw.stBid := by
    refine ⟨?_, ?_, ?_⟩
    · have hmaI : readIntField? prog.tags m3 (.ptr dw.stBid 0) "internal_state" "match_available" = some 0 := by
        have hma' := hma
        unfold readIntField? at hma' ⊢
        rw [hint3 "match_available" (by decide), hrf2 "match_available" (by decide),
          hint1 "match_available" (by decide)]; exact hma'
      exact readNatField?_of_readIntField?_nonneg hmaI (by omega)
    · have hsn1' := hsn1
      unfold readNatField? at hsn1' ⊢
      rw [hint3 "sym_next" (by decide), hrf2 "sym_next" (by decide)]; exact hsn1'
    · have hb3 : readIntField? prog.tags m3 (.ptr dw.stBid 0) "internal_state" "block_start" = some (ssS : Int) := by
        have hbs2' := hbs2
        unfold readIntField? at hbs2' ⊢; rw [hint3 "block_start" (by decide)]; exact hbs2'
      have hs3 : readNatField? prog.tags m3 (.ptr dw.stBid 0) "internal_state" "strstart" = some ssS := by
        have hss1' := hss1
        unfold readNatField? at hss1' ⊢; rw [hint3 "strstart" (by decide), hrf2 "strstart" (by decide)]; exact hss1'
      rw [hb3, hs3]; rfl
  refine ⟨aO3, hinv3b.1.2.2.2.2.2.2.2.1, r_ao3, hpd3, hwr3, fun hpos => ?_, fun h0 hl pdv hpdv hpd0 => ?_,
    fun h0 hl => hR0 m3 hstep ⟨sb, soff, hinv3b.1.2.2.2.2.2.2.2.1, h0 ▸ r_ao3⟩ hl hslk3,
    fun h0 hl => hR2 m3 hstep ⟨sb, soff, hinv3b.1.2.2.2.2.2.2.2.1, h0 ▸ r_ao3⟩ hl hslk3 hfin3⟩
  · refine hN m3 hstep (flushBlock_pre2 hp hstrm hsn hpost heff12 hrf2 hinv2' hfpp q5 hbs2 hlf r_ao3 hpos) hlk3 ?_ hfin3
    unfold readNatField? at hsn1 ⊢
    rw [hint3 "sym_next" (by decide), hrf2 "sym_next" (by decide)]; exact hsn1
  · have hpdN : readNatField? prog.tags m3 (.ptr dw.stBid 0) "internal_state" "pending" = some 0 := by
      unfold readNatField?; rw [hpdv]
      simp only [IntKind.signed]
      first | exact congrArg some hpd0 | simp [hpd0] | (simp; exact hpd0)
    have e0 : pd3 = 0 := Option.some.inj (r_pd3.symm.trans hpdN)
    dsimp only at hrest
    obtain ⟨_, _, hpo3, _⟩ := hrest
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rpb, _⟩ := hinv3b.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    refine hN0 m3 hstep ⟨sb, soff, hinv3b.1.2.2.2.2.2.2.2.1, h0 ▸ r_ao3⟩ hl hpdN ((hpo3 e0).trans rpb.symm) ?_ ?_ hslk3 hfin3
    · unfold readNatField? at hsn1 ⊢
      rw [hint3 "sym_next" (by decide), hrf2 "sym_next" (by decide)]; exact hsn1
    · intro fld hm
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl <;>
        exact (hint3 _ (by decide)).trans ((hrf2 _ (by decide)).trans (hint1 _ (by decide)))

theorem flushBlockObl_of_fastPre {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) {K : ContPost}
    {r : RegEnv} {m : Mem} {os : OSState} {stBid : BlockId} {flush : BitVec IntKind.i32.bits}
    {lastV : Int} {sn : Nat}
    (hs_r : r.lookup "s" = some (.ptr stBid 0, huffSPtrTy))
    (hreg1 : r.lookup "_tr_flush_block" = none) (hreg2 : r.lookup "flush_pending" = none)
    (hreg3 : r.lookup "need_more" = none) (hreg4 : r.lookup "finish_started" = none)
    (hlast : lastV = 0 ∨ lastV = 1)
    (hp : dbA1_FastPreO prog gEnv m0 os0 m os [.ptr stBid 0, .int .i32 flush])
    (hsn : readNatField? prog.tags m (.ptr stBid 0) "internal_state" "sym_next" = some sn) (hsn0 : 0 < sn)
    (hlf : dbA2_LF prog.tags m stBid)
    (hN : ∀ m3, DeflateBlockStep prog gEnv m0 os0 m os [.ptr stBid 0, .int .i32 flush] m3 →
      DeflateFastPre2 prog gEnv m0 os0 m3 os [.ptr stBid 0, .int .i32 flush] →
      readNatField? prog.tags m3 (.ptr stBid 0) "internal_state" "lookahead" =
        readNatField? prog.tags m (.ptr stBid 0) "internal_state" "lookahead" →
      readNatField? prog.tags m3 (.ptr stBid 0) "internal_state" "sym_next" = some 0 →
      K.normal { regs := r, stack := [], mem := m3, os := os })
    (hR0 : ∀ m3, DeflateBlockStep prog gEnv m0 os0 m os [.ptr stBid 0, .int .i32 flush] m3 →
      (∃ sb soff, readField? prog.tags m3 (.ptr stBid 0) "internal_state" "strm" = some (.ptr sb soff) ∧
        readNatField? prog.tags m3 (.ptr sb soff) "z_stream_s" "avail_out" = some 0) →
      lastV = 0 → (∀ dw : DeflateWitness, dw.stBid = stBid → dbN1_RestSlackO prog.tags m3 dw) → K.onReturn (.int .u32 0) m3 os)
    (hR2 : ∀ m3, DeflateBlockStep prog gEnv m0 os0 m os [.ptr stBid 0, .int .i32 flush] m3 →
      (∃ sb soff, readField? prog.tags m3 (.ptr stBid 0) "internal_state" "strm" = some (.ptr sb soff) ∧
        readNatField? prog.tags m3 (.ptr sb soff) "z_stream_s" "avail_out" = some 0) →
      lastV = 1 → (∀ dw : DeflateWitness, dw.stBid = stBid → dbN1_RestSlackO prog.tags m3 dw) → K.onReturn (.int .u32 2) m3 os)
    (hN0 : ∀ m3, DeflateBlockStep prog gEnv m0 os0 m os [.ptr stBid 0, .int .i32 flush] m3 →
      (∃ sb soff, readField? prog.tags m3 (.ptr stBid 0) "internal_state" "strm" = some (.ptr sb soff) ∧
        readNatField? prog.tags m3 (.ptr sb soff) "z_stream_s" "avail_out" = some 0) →
      lastV = 1 → readNatField? prog.tags m3 (.ptr stBid 0) "internal_state" "pending" = some 0 →
      readField? prog.tags m3 (.ptr stBid 0) "internal_state" "pending_out" =
        readField? prog.tags m3 (.ptr stBid 0) "internal_state" "pending_buf" →
      readNatField? prog.tags m3 (.ptr stBid 0) "internal_state" "sym_next" = some 0 →
      (∀ fld, fld ∈ (["lookahead", "match_available", "level"] : List String) →
        readField? prog.tags m3 (.ptr stBid 0) "internal_state" fld =
          readField? prog.tags m (.ptr stBid 0) "internal_state" fld) →
      (∀ dw : DeflateWitness, dw.stBid = stBid → dbN1_RestSlackO prog.tags m3 dw) → K.normal { regs := r, stack := [], mem := m3, os := os }) :
    FlushBlockObl prog gEnv m0 os0 K r m os stBid lastV :=
  dbN2_flushBlockObl_of_fastPre h hs_r hreg1 hreg2 hreg3 hreg4 hlast hp hsn hsn0 hlf
    (fun m3 a b c d _ => hN m3 a b c d) hR0 (fun m3 a b c d _ => hR2 m3 a b c d)
    (fun m3 a b c d e f g _ => hN0 m3 a b c d e f g)

/-- The measure does not grow along a `DeflateBlockStep` that keeps `lookahead`. -/
theorem blockLoopMeas_step_le {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {r : RegEnv} {stk stk' : Env} {m m3 : Mem} {os os3 os' : OSState} {stBid : BlockId}
    {flush : BitVec IntKind.i32.bits} {ty : CTy}
    (hs_r : r.lookup "s" = some (.ptr stBid 0, ty))
    (hstep : DeflateBlockStep prog gEnv m0 os0 m os [.ptr stBid 0, .int .i32 flush] m3)
    (hlk : readNatField? prog.tags m3 (.ptr stBid 0) "internal_state" "lookahead" =
      readNatField? prog.tags m (.ptr stBid 0) "internal_state" "lookahead") :
    blockLoopMeas prog.tags { regs := r, stack := stk, mem := m3, os := os3 } ≤
      blockLoopMeas prog.tags { regs := r, stack := stk', mem := m, os := os' } := by
  rcases hstep with ⟨_, flush', sb, soff, dw, nI, nI', nO, nO', aI, aI', aO, aO', hargs, hinv0, hinv1, _, _,
    _, s_ai, _, _, _, s_ai1, _, _, haI, -⟩
  have e : dw.stBid = stBid := by
    have := (List.cons.inj hargs).1; injection this with e1; exact e1.symm
  subst e
  unfold blockLoopMeas
  simp only [hs_r]
  rw [hlk, hinv0.1.2.2.2.2.2.2.2.1, hinv1.1.2.2.2.2.2.2.2.1]
  dsimp only
  rw [s_ai, s_ai1]
  simp only [Option.getD_some]
  omega

/-- A `return` (`need_more` or `finish_started`) right after a step that left `avail_out = 0`. -/
theorem blockPost_refl_of_step {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m m3 : Mem} {os : OSState} {stBid : BlockId} {flush : BitVec IntKind.i32.bits}
    {rr : BitVec IntKind.u32.bits}
    (hstep : DeflateBlockStep prog gEnv m0 os0 m os [.ptr stBid 0, .int .i32 flush] m3)
    (hao : ∃ sb soff, readField? prog.tags m3 (.ptr stBid 0) "internal_state" "strm" = some (.ptr sb soff) ∧
        readNatField? prog.tags m3 (.ptr sb soff) "z_stream_s" "avail_out" = some 0)
    (hr : rr.toInt = 0 ∨ rr.toInt = 2) (hr23 : rr.toInt = 2 → flush.toInt = 4)
    (hfin : rr.toInt = 2 → dbN2_Fin prog.tags m3 stBid)
    (hslkX : ∀ dw : DeflateWitness, dw.stBid = stBid → dbN1_RestSlackO prog.tags m3 dw) :
    dbA1_FrozenBlockPostO prog gEnv m0 os0 m3 os [.ptr stBid 0, .int .i32 flush] (.int .u32 rr) m3 os := by
  refine ⟨?_, dbN2_X_of_fin (by rcases hr with h | h <;> omega)
    (fun h => hfin (by rcases h with h | h <;> rcases hr with h' | h' <;> omega))⟩
  rcases hstep with ⟨hlib3, flush', sb, soff, dw, nI, nI', nO, nO', aI, aI', aO, aO', hargs, hinv0, hinv1, _, _,
    _, _, _, _, s_ni1, s_ai1, s_no1, s_ao1, -⟩
  have hA : stBid = dw.stBid ∧ flush = flush' := by
    simp only [List.cons.injEq, Val.ptr.injEq, Val.int.injEq, heq_eq_eq, true_and, and_true] at hargs
    exact hargs
  obtain ⟨hA1, hA2⟩ := hA
  subst stBid flush'
  obtain ⟨sb', soff', hst', hao'⟩ := hao
  have es := hinv1.1.2.2.2.2.2.2.2.1.symm.trans hst'
  simp only [Option.some.injEq, Val.ptr.injEq] at es
  obtain ⟨rfl, rfl⟩ := es
  have ea : aO' = 0 := Option.some.inj (s_ao1.symm.trans hao')
  subst ea
  rcases hinv1.1.2.2.2.2.2.2.2.2.2.2.2.2.1 with ⟨wbits, wsize, wmask, winSize, w1, w2, w3, w4, w5, w6, w7, w8,
    w9, w10, w11, w12, w13, w14, w15, _hh,
    bsS, mlS, pmS, maS, ssS, msS, lkS, plS, mcS, mlzS, gmS, nmS, insS, slS, hwS, wblk,
    q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15,
    e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, wb, wbytes⟩
  obtain ⟨_, _, _, pdS, _, _, _, _, _, _, _, _, _, _, _, _, _, rpd, _⟩ :=
    hinv1.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hmav : readNatField? prog.tags m3 (.ptr dw.stBid 0) "internal_state" "match_available" = some maS.toNat :=
    readNatField?_of_readIntField?_nonneg q4 (by omega)
  exact deflateBlockPost_refl hlib3 hinv1 s_ni1 s_ai1 s_no1 s_ao1 q7 hmav rpd (hslk := hslkX dw rfl)
    (by omega)
    (fun h => by omega)
    (fun h => by rcases hr with h' | h' <;> omega)
    (fun _ => rfl)
    (fun h => by rcases h with h | h
                 · exact hr23 h
                 · rcases hr with h' | h' <;> omega)
    (fun _ => Or.inl rfl)

/-- `HuffFlushGlue` holds. -/
theorem huffFlushGlue_holds {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) : HuffFlushGlue prog gEnv m0 os0 := by
  intro K s0 r m os n stBid flush bfv hl1 hl2 hr0 hs0 hem hbf hbf0 hN hR
  obtain ⟨hos, _, hregs, stBid', flush', bfv', hl1', hl2', hbf', hFP, hcomp, hmeas, _, hnz⟩ := hem
  rw [hl1] at hl1'; rw [hl2] at hl2'
  simp only [Option.some.injEq, Prod.mk.injEq, Val.ptr.injEq, Val.int.injEq, heq_eq_eq, true_and,
    and_true] at hl1' hl2'
  subst hl1' hl2'
  have ebf : bfv' = bfv := by
    rw [hbf] at hbf'
    simp only [Option.some.injEq, Prod.mk.injEq, Val.int.injEq, heq_eq_eq, true_and, and_true] at hbf'
    exact hbf'.symm
  subst ebf
  obtain ⟨⟨sn, hsn, hsn0⟩, hlf⟩ := hnz hbf0
  dsimp only at hos hregs hFP hcomp hmeas hsn hlf
  subst hos
  have hs_r : r.lookup "s" = some (.ptr stBid 0, huffSPtrTy) := (hregs "s" (by decide)).trans hl1
  have hn : ∀ x, x ≠ "bflush" → x ≠ "flush" → x ≠ "s" → r.lookup x = s0.regs.lookup x :=
    fun x h1 _ _ => hregs x h1
  refine flushBlockObl_of_fastPre h hs_r (by rw [hregs _ (by decide), hr0]; rfl)
    (by rw [hregs _ (by decide), hr0]; rfl) (by rw [hregs _ (by decide), hr0]; rfl)
    (by rw [hregs _ (by decide), hr0]; rfl) (Or.inl rfl) hFP hsn hsn0 hlf
    (fun m3 hstep hpre2 hlk _ => ?_) (fun m3 hstep hao _ hsl => ?_) (fun _ _ _ hl => absurd hl (by decide))
    (fun _ _ _ hl => absurd hl (by decide))
  · have hle := blockLoopMeas_step_le (stk := []) (stk' := []) (os3 := s0.os) (os' := s0.os) hs_r hstep hlk
    refine hN _ rfl rfl (by omega) ⟨rfl, hs0.symm, hregs, ⟨_, hbf⟩, stBid, flush, hl1, hl2, hpre2,
      fun _ _ _ hh => hcomp _ _ _ (deflateBlockPost_of_step hFP hstep hh), rfl⟩
  · exact hR _ _ _ (hcomp _ _ _ (deflateBlockPost_of_step hFP hstep
      (blockPost_refl_of_step (hslkX := hsl) hstep hao (Or.inl (by decide)) (fun h => absurd h (by decide)) (fun h => absurd h (by decide)))))

end Zlib.Proof

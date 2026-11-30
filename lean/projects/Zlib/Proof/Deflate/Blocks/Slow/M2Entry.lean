import Zlib.Proof.Deflate.Blocks.LazyEnv
import Zlib.Proof.Deflate.Blocks.Slow.M2

/-!
# `deflate_slow` prev-match arm: the insert-loop entry facts (`Zlib.Proof.DeflateBlocksSlowM2Entry`)

Proves K2's `dbK2_LoopEntryObl` (the hash state `dbD4_P` at `strstart` and the static facts `dbK2_Static`
at the loop-entry memory) by frame transport from the pre-insert invariant, under one named premise:
`dbM2_SlowHorizon`, `strstart + MIN_LOOKAHEAD ≤ window_size` at the arms context (the slow analogue of
`dbC2_MidHorizon`, which `DeflateBlocksE1` derives from `HWOk` for `deflate_fast`). Two cases:
`lookahead ≥ 3` (the `INSERT_STRING` at `strstart` ran: `dbD4_P_init`) and `lookahead < 3` (no insert;
the chain invariant at bound `strstart` is lifted to `strstart + 1`, `dbM2_vpc_succ`).
-/

namespace Zlib.Proof

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate
open Zlib.Proof.TreesCore Zlib.Proof.TreesBuild Zlib.Proof.TreesTallyDetect

set_option maxRecDepth 200000
set_option maxHeartbeats 8000000

/-- Narrowed (horizon at the arms context): `strstart + MIN_LOOKAHEAD ≤ window_size`. -/
def dbM2_SlowHorizon (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) : Prop :=
  ∀ (K : ContPost) (L : Nat) (s0 : SymState) (r r' : RegEnv) (m m3 m5 : Mem) (os : OSState) (n : Nat)
    (stBid : BlockId) (flush : BitVec IntKind.i32.bits) (look ss ml ms hv : Nat),
    dbP6_ArmsCtx prog gEnv m0 os0 K L s0 r r' m m3 m5 os n stBid flush look ss ml ms hv →
    ∀ ws, readNatField? prog.tags m (.ptr stBid 0) "internal_state" "window_size" = some ws → ss + 262 ≤ ws

theorem dbM2_reach_le {tags : TypeEnv} {m : Mem} {hb pb : BlockId} {hs ws b p : Nat}
    (h : PrevReachable tags m hb pb hs ws b p) : p ≤ b := by
  cases h <;> assumption

theorem dbM2_reach_down {tags : TypeEnv} {m : Mem} {hb pb : BlockId} {hs ws b : Nat}
    (hV : ValidPrevChain tags m hb pb hs ws b) :
    ∀ p, PrevReachable tags m hb pb hs ws (b + 1) p → PrevReachable tags m hb pb hs ws b p := by
  intro p hr
  induction hr with
  | @head i hv hi h0 _ hw hrd =>
    obtain ⟨hv', hr', hle⟩ := hV.1 i hi
    rw [hrd] at hr'
    have e := dbD4_u16_inj hr'
    subst e
    exact .head hi h0 hle (by omega) hrd
  | @step q pv _ h0 _ hw hrd ih =>
    obtain ⟨pv', hr', hlt⟩ := hV.2 q ih
    rw [hrd] at hr'
    have e := dbD4_u16_inj hr'
    subst e
    have hq := dbM2_reach_le ih
    exact .step ih h0 (by omega) (by omega) hrd

theorem dbM2_vpc_succ {tags : TypeEnv} {m : Mem} {hb pb : BlockId} {hs ws b : Nat}
    (hV : ValidPrevChain tags m hb pb hs ws b) : ValidPrevChain tags m hb pb hs ws (b + 1) :=
  ⟨fun i hi => let ⟨hv, hr, hle⟩ := hV.1 i hi; ⟨hv, hr, by omega⟩, fun p hp => hV.2 p (dbM2_reach_down hV p hp)⟩

/-- The bytes of the state block the arm changes between the insertion and the loop entry. -/
def dbM2_Mod (lc dc : Nat) (i : Nat) : Prop :=
  (160 ≤ i ∧ i < 188) ∨ (5900 ≤ i ∧ i < 5904) ∨ (212 + 4 * lc ≤ i ∧ i < 212 + 4 * lc + 2) ∨
    (2504 + 4 * dc ≤ i ∧ i < 2504 + 4 * dc + 2)

theorem dbM2_fields_disjoint :
    internalStateSchema.fields.all (fun f =>
      decide (f.name ∈ (["ins_h", "match_length", "prev_match", "match_available", "strstart", "match_start",
        "lookahead", "prev_length", "sym_next", "dyn_ltree", "dyn_dtree"] : List String)) ||
      decide (f.off + f.sz ≤ 160) || (decide (188 ≤ f.off) && decide (f.off + f.sz ≤ 212)) ||
      (decide (2748 ≤ f.off) && decide (f.off + f.sz ≤ 5900)) || decide (5904 ≤ f.off)) = true := by
  decide

theorem dbM2_field_untouched {fld : String} {lc dc : Nat} (hlc : lc < 573) (hdc : dc < 61)
    (hnf : fld ∉ (["ins_h", "match_length", "prev_match", "match_available", "strstart", "match_start",
        "lookahead", "prev_length", "sym_next", "dyn_ltree", "dyn_dtree"] : List String)) :
    ∀ fd ∈ internalStateSchema.fields, fd.name = fld → ∀ j < fd.sz, ¬ dbM2_Mod lc dc (fd.off + j) := by
  intro fd hmem hname j hj hmod
  subst hname
  have := List.all_eq_true.mp dbM2_fields_disjoint fd hmem
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at this
  unfold dbM2_Mod at hmod
  rcases this with ((((h | h) | ⟨h1, h2⟩) | ⟨h1, h2⟩) | h)
  · exact hnf h
  all_goals omega

theorem dbM2_loopEntry_holds {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (hHor : dbM2_SlowHorizon prog gEnv m0 os0) :
    dbK2_LoopEntryObl prog gEnv m0 os0 := by
  intro K L s0 r r' m m3 m5 m6 os n stBid flush look ss ml ms hv ml6 ma6 pbufBid pm sn se litBuf oldL oldD MI
    m7 m8 m9 hctx hpost h3 _ hFa hMI htbm hbm78 hrd8 hbm89
  have hok := internalStateLayoutOK_of_init h
  have hcs := internalStateSchemaComplete_of_init h
  have hHz := hHor K L s0 r r' m m3 m5 os n stBid flush look ss ml ms hv hctx
  obtain ⟨_, _, dw, sblk0, s5C, hstC, hinv, hsb0, hs5C, _, _, _, hrvC⟩ := dbC3_ctx_frame h hctx
  obtain ⟨hl1, _, _, _, _, hmid, hlkC, hssC, hmlC, _, hins, _, _, _, hbm35, _⟩ := hctx
  obtain ⟨_, _, _, _, stBid', flush', hl1', _, hpre, _⟩ := hmid
  rw [hl1] at hl1'
  simp only [Option.some.injEq, Prod.mk.injEq, Val.ptr.injEq, and_true] at hl1'
  subst hl1'
  obtain ⟨⟨_, sP2, fl2, lvl, hargs2, hlvl, hlvl0⟩, _⟩ := hpre
  obtain ⟨rfl, -⟩ := List.cons.inj hargs2
  subst hstC
  -- the invariant at `m`
  rcases hinv.1.2.2.2.2.2.2.2.2.2.2.2.2.1 with ⟨wbits, wsize, wmask, winSize, _, rws, rwm, rwz, _, wb2, wb3, wb4, wb5,
    rwin, hwhW, r6', hpbR, hpba, hpnp, hhash, bsS, mlS, _, maS, ssS, _, lkS, _, _, _, _, _, insS, _, hwS, wblkW,
    q1, q2, _, q4, q5, _, q7, _, _, _, _, _, q13, _, _, _, _, c2, c3, _, _, _, hma1, _, _, _, _, hwbW, hwbytesW⟩
  have e7 : look = lkS := Option.some.inj (hlkC.symm.trans q7)
  have e5 : ss = ssS := Option.some.inj (hssC.symm.trans q5)
  have e2 : ml = mlS := Option.some.inj (hmlC.symm.trans q2)
  subst e7 e5 e2
  rcases hinv.1.2.2.2.2.2.2.2.2.2.2.2.1 with ⟨_, _, lastFlushS, levelS, strategyS, _, _, _, r3l, r5l, _, _, r6l, _, _⟩
  have hcl := hinv.2.1.2.2 ml maS look levelS strategyS lastFlushS bsS ss insS q2 q4 q7 r5l r6l r3l q1 q5 q13
  obtain ⟨ihS, hbits, hsS, hmS, hshS, hblkS, f1, _, f3, f4, f5, _, g2, g3, g4, _, g6, g7, f6', hmbS, _, k2, k3,
    _, k5, hrdS⟩ := hhash
  rcases hinv.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1 with ⟨lbS, _, _, _, _, _, _, _, mtS, _, _, _, _, _, _, _, _, _, rsym, _, _,
    _, _, rmt, _⟩
  rcases hinv.1 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hchain, _⟩
  obtain ⟨pblkR, hpbR', _, hprwR, hpszR, _⟩ := hpbR
  obtain ⟨wblk', hwb', _, _, hwsz, _⟩ := hwhW
  rw [hwbW, Option.some.injEq] at hwb'
  subst hwb'
  have hnd := hinv.1.1
  simp only [DeflateWitness.ownedList, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
    not_or] at hnd
  have hne_sp : dw.stBid ≠ dw.prevBid := hnd.1.2.1
  have hne_sh : dw.stBid ≠ dw.headBid := hnd.1.2.2.1
  have hne_ph : dw.prevBid ≠ dw.headBid := hnd.2.2.1.1
  have hne_sw : dw.stBid ≠ dw.winBid := hnd.1.1
  have hne_wp : dw.winBid ≠ dw.prevBid := hnd.2.1.1
  have hne_wh : dw.winBid ≠ dw.headBid := hnd.2.1.2.1
  have hne_wb : dw.winBid ≠ dw.pbufBid := hnd.2.1.2.2
  have hne_pb : dw.prevBid ≠ dw.pbufBid := hnd.2.2.1.2
  have hne_hb : dw.headBid ≠ dw.pbufBid := hnd.2.2.2.1
  -- the arm facts; `pbufBid` is the witness's pending buffer
  obtain ⟨_, _, _, _, _, _, _, _, _, _, h258, _, _, hpmF, hdF, _, hne, ⟨sblk6, hsb6, _, hrw6, hsz6, hba6⟩, _, _, _,
    hsymBuf6, _⟩ := hFa
  have hsym_m : Sem.readVal prog.tags m dw.stBid 5888 (.ptr (.typedef "uchf" (.typedef "uch" (.int .u8)))) =
      some (.ptr dw.pbufBid (Int64.ofNat lbS)) := by
    simpa using readVal_of_readField?_schema hok rfl fd_sym_buf rsym
  have hsym6 := hsymBuf6
  rw [show (5888 : Int64) = Int64.ofNat 5888 from rfl] at hsym6 hsym_m
  rw [hpost.1.readVal_nat_unchanged hs5C (by omega) (fun j hj hP => by rw [sizeofTy_ptr] at hj; omega),
    hrvC 5888 _ (by omega) (fun j hj hP => by rw [sizeofTy_ptr] at hj; omega), hsym_m] at hsym6
  simp only [Option.some.injEq, Val.ptr.injEq] at hsym6
  obtain ⟨epbuf, _⟩ := hsym6
  subst epbuf
  -- the insertion frame `m → m3`
  have hfr : FastInsFrame m m3 dw := by
    rcases hins with ⟨_, hm3, _⟩ | ⟨_, oldHv, _, hpI⟩
    · subst hm3
      exact ⟨fun _ _ _ _ => rfl, fun s0' hs0' => ⟨s0', hs0', BlockMetaEq.refl _, fun _ _ => rfl⟩⟩
    · obtain ⟨_, _, pb, hb, _, _, _, _, m1, m2, _, _, _, _, hpv, hhd, _, _, _, hbm, _, _, _, _, _, hmmP, _, _, _, _,
        hmmH, _, _⟩ := hpI
      have epb : pb = dw.prevBid := by
        have := Option.some.inj (hpv.symm.trans r6'); injection this
      have ehb : hb = dw.headBid := by
        have := Option.some.inj (hhd.symm.trans f6'); injection this
      subst epb ehb
      refine ⟨fun b h1 h2 h3' => (hmmH.2.1 b h2).trans ((hmmP.2.1 b h3').trans (hbm.otherEq b h1)), fun s0' hs0' => ?_⟩
      obtain ⟨s1, hs1, hme, hby⟩ := hbm.blkRel s0' hs0'
      exact ⟨s1, (hmmH.2.1 _ hne_sh).trans ((hmmP.2.1 _ hne_sp).trans hs1), hme, fun i hi => hby i hi⟩
  obtain ⟨sA, hsA, _, _⟩ := hfr.2 sblk0 hsb0
  -- the arm's frame `m3 → m9`
  obtain ⟨_, hlidx⟩ := rlLIdx_eq h3 h258
  have hlc573 : rlLIdx ml < 573 := by omega
  have hdc61 : fdDCode (dbM2_ud ss pm) < 61 := by
    have := fdDCode_lt h hpmF.2 hdF; omega
  have T := ((((TwoBlkMut.of_blkMut1 hne hbm35).trans (TwoBlkMut.of_blkMut1 hne hpost.1)).trans htbm).trans
    (TwoBlkMut.of_blkMut1 hne hbm78)).trans (TwoBlkMut.of_blkMut1 hne hbm89)
  have Tm : TwoBlkMut m3 m9 dw.stBid dw.pbufBid (dbM2_Mod (rlLIdx ml) (fdDCode (dbM2_ud ss pm)))
      (fun i => litBuf + sn ≤ i ∧ i < litBuf + sn + 3) :=
    T.mono (fun i hi => by unfold dbM2_Mod; omega) (fun i hi => by simp only [or_false, false_or] at hi; exact hi)
  have hrf9 : ∀ fld, fld ∉ (["ins_h", "match_length", "prev_match", "match_available", "strstart", "match_start",
      "lookahead", "prev_length", "sym_next", "dyn_ltree", "dyn_dtree"] : List String) →
      readField? prog.tags m9 (.ptr dw.stBid 0) "internal_state" fld =
        readField? prog.tags m (.ptr dw.stBid 0) "internal_state" fld := by
    intro fld hnf
    have hfi : fld ≠ "ins_h" := fun e => hnf (by rw [e]; decide)
    exact (Tm.readField?1_unchanged hok hcs hsA (dbM2_field_untouched hlc573 hdc61 hnf)).trans
      (hfr.readField?_st hok hcs hsb0 (fif_field_untouched hfi))
  have r_pv9 : readField? prog.tags m9 (.ptr dw.stBid 0) "internal_state" "prev" = some (.ptr dw.prevBid 0) :=
    (hrf9 "prev" (by decide)).trans r6'
  have r_hd9 : readField? prog.tags m9 (.ptr dw.stBid 0) "internal_state" "head" = some (.ptr dw.headBid 0) :=
    (hrf9 "head" (by decide)).trans f6'
  have r_hm9 : readField? prog.tags m9 (.ptr dw.stBid 0) "internal_state" "hash_mask" =
      some (.int .u32 (BitVec.ofNat 32 (hsS - 1))) := by
    rw [hrf9 "hash_mask" (by decide), ← g4]
    exact (readField?_u32_of_readNatField?_bl hok rfl (by deflate_schema_field_tac) rfl f4).2
  have r_wm9 : readField? prog.tags m9 (.ptr dw.stBid 0) "internal_state" "w_mask" =
      some (.int .u32 (BitVec.ofNat 32 (wsize - 1))) := by
    rw [hrf9 "w_mask" (by decide), ← wb4]
    exact (readField?_u32_of_readNatField?_bl hok rfl (by deflate_schema_field_tac) rfl rwm).2
  have r_sh9 : readField? prog.tags m9 (.ptr dw.stBid 0) "internal_state" "hash_shift" =
      some (.int .u32 (BitVec.ofNat 32 hshS)) := by
    rw [hrf9 "hash_shift" (by decide)]
    exact (readField?_u32_of_readNatField?_bl hok rfl (by deflate_schema_field_tac) rfl f5).2
  have r_win9 : readField? prog.tags m9 (.ptr dw.stBid 0) "internal_state" "window" = some (.ptr dw.winBid 0) :=
    (hrf9 "window" (by decide)).trans rwin
  have hih93 : Sem.readVal prog.tags m9 dw.stBid (Int64.ofNat 128) (.int .u32) =
      Sem.readVal prog.tags m3 dw.stBid (Int64.ofNat 128) (.int .u32) :=
    Tm.readVal1_nat_unchanged hsA (by omega) (fun j hj hP => by
      rw [sizeofTy_int] at hj; dsimp only [IntKind.bytes, IntKind.bits] at hj; unfold dbM2_Mod at hP; omega)
  have hhd9 : m9.blocks dw.headBid = m3.blocks dw.headBid := Tm.otherEq _ (Ne.symm hne_sh) hne_hb
  have hpv9 : m9.blocks dw.prevBid = m3.blocks dw.prevBid := Tm.otherEq _ (Ne.symm hne_sp) hne_pb
  have hwin9 : m9.blocks dw.winBid = m.blocks dw.winBid :=
    (Tm.otherEq _ (Ne.symm hne_sw) hne_wb).trans (hfr.1 _ (Ne.symm hne_sw) hne_wh hne_wp)
  obtain ⟨s7, hs7, hm7, _⟩ := htbm.blk1Rel sblk6 hsb6
  obtain ⟨s8, hs8, hm8, _⟩ := hbm78.blkRel s7 hs7
  obtain ⟨s9, hs9, hm9, _⟩ := hbm89.blkRel s8 hs8
  -- numbers
  have hpwb : 2 ^ wbits ≤ 2 ^ 15 := Nat.pow_le_pow_right (by decide) wb2
  have h15 : (2 : Nat) ^ 15 = 32768 := by decide
  have hwpos : 0 < wsize := by rw [wb3]; exact Nat.two_pow_pos _
  have hpw2 : 0 < 2 ^ hbits := Nat.two_pow_pos _
  have hpwh : 2 ^ hbits ≤ 2 ^ 16 := Nat.pow_le_pow_right (by decide) g2
  have hz := hHz winSize rwz
  obtain ⟨hma, hmllk⟩ := hcl.1 h3
  have hss1 : 1 ≤ ss := hma1 hma
  have hMI' := hMI
  unfold dbK2_MIok at hMI'
  rw [show (2 : Nat) ^ 32 = 4294967296 from rfl] at hMI'
  have hN9 : ∀ fld, fld ∉ (["ins_h", "match_length", "prev_match", "match_available", "strstart", "match_start",
      "lookahead", "prev_length", "sym_next", "dyn_ltree", "dyn_dtree"] : List String) →
      readNatField? prog.tags m9 (.ptr dw.stBid 0) "internal_state" fld =
        readNatField? prog.tags m (.ptr dw.stBid 0) "internal_state" fld :=
    fun fld hf => by unfold readNatField?; rw [hrf9 fld hf]
  have hlk32 : look < 2 ^ 32 := (readVal_u32_of_readNatField?_schema hok rfl
    (fd := ⟨"lookahead", 180, .typedef "uInt" (.int .u32), 4, 4⟩) rfl rfl q7).1
  have hw1 : BitVec.ofNat 32 look - dbG4_w1 ml = BitVec.ofNat 32 (look - (ml - 1)) := by
    have e : (dbG4_w1 ml).toNat = ml - 1 := by
      unfold dbG4_w1
      rw [show valIntNum IntKind.i32 (BitVec.ofInt IntKind.i32.bits 1) = 1 from by decide]
      show (BitVec.ofInt 32 ((BitVec.ofNat 32 ml).toNat : Int) - BitVec.ofInt 32 1).toNat = ml - 1
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : ml < 2 ^ 32), BitVec.ofInt_natCast, BitVec.toNat_sub,
        BitVec.toNat_ofNat, show (BitVec.ofInt 32 1).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega : ml < 2 ^ 32)]
      omega
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub, e, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega
  have hlk9 : readNatField? prog.tags m9 (.ptr dw.stBid 0) "internal_state" "lookahead" =
      some (look - (ml - 1)) := by
    refine readNatField?_of_readVal_u32_bl hok (fld := "lookahead")
      (fd := ⟨"lookahead", 180, .typedef "uInt" (.int .u32), 4, 4⟩) rfl rfl ?_ (by omega)
    rw [hbm89.readVal_nat_unchanged (off := 180) (ty := .int .u32) hs8 (by omega) (fun j hj hP => by
      rw [sizeofTy_int] at hj; dsimp only [IntKind.bytes, IntKind.bits] at hj; omega), hrd8, hw1]
  have hss16 : ss < 65536 := by omega
  have hHd : dbH2_HeadAt prog.tags m9 m9 dw.stBid dw.headBid hsS (ss + 1) (ss + (ml - 2) + 1) := by
    intro ins la h1 h2 i hi
    have e1 : ins = insS := Option.some.inj (h1.symm.trans ((hN9 "insert" (by decide)).trans q13))
    have e2 : la = look - (ml - 1) := Option.some.inj (h2.symm.trans hlk9)
    subst e1 e2
    have hlv0 : lvl ≠ 0 := by omega
    obtain ⟨hcore1, _⟩ := hinv.2.2.1.1 lvl mtS hsS wsize ss ins hlvl rmt f3 rws q5 q13
    obtain ⟨hhor1, _⟩ := hinv.2.2.1.2 lvl mtS hsS wsize ss look hlvl rmt f3 rws q5 q7
    obtain ⟨hv, hr, hc⟩ := hcore1 (Or.inl hlv0) i hi
    obtain ⟨hv', hr', hc'⟩ := hhor1 (Or.inl hlv0) i hi
    rw [hr] at hr'
    have ehv := dbD4_u16_inj hr'
    subst ehv
    have hcomb : hv.toNat = 0 ∨ (hv.toNat + ins < ss + 1 ∧ hv.toNat + 3 ≤ ss + (ml - 2) + 1 + (look - (ml - 1))) := by
      rcases hc with h0 | h0
      · exact Or.inl h0
      · rcases hc' with h0' | h0'
        · exact Or.inl h0'
        · exact Or.inr ⟨by omega, by omega⟩
    rcases hins with ⟨_, hm3, _⟩ | ⟨hlk3, oldHv, _, hpI⟩
    · have e9 : m9.blocks dw.headBid = m.blocks dw.headBid := by rw [hhd9, hm3]
      exact ⟨hv, by rw [readVal_eq_of_blocks_eq prog.tags e9]; exact hr, hcomb⟩
    · obtain ⟨_, _, pb, hb, _, hblk, W, _, m1, m2, _, _, _, _, hpv, hhd, _, hhb, _, hbm, _, _, _,
        _, _, hmmP, _, _, _, _, _, hrdH, hothH⟩ := hpI
      have epb : pb = dw.prevBid := by
        have := Option.some.inj (hpv.symm.trans r6'); injection this
      have ehb : hb = dw.headBid := by
        have := Option.some.inj (hhd.symm.trans f6'); injection this
      subst epb ehb
      have ehblk : hblkS = hblk := Option.some.inj (hmbS.symm.trans hhb)
      subst ehblk
      have hins0 : ins = 0 := hcl.2.2 hlk3
      by_cases hiW : i = W.toNat
      · subst hiW
        refine ⟨BitVec.ofNat 16 ss, by rw [readVal_eq_of_blocks_eq prog.tags hhd9]; exact hrdH, Or.inr ?_⟩
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hss16]
        omega
      · refine ⟨hv, ?_, hcomb⟩
        rw [readVal_eq_of_blocks_eq prog.tags hhd9, hothH i hiW (by omega),
          readVal_eq_of_blocks_eq prog.tags ((hmmP.2.1 _ (Ne.symm hne_ph)).trans (hbm.otherEq _ (Ne.symm hne_sh)))]
        exact hr
  suffices hPm9 : dbD4_P prog.tags dw.stBid dw.headBid dw.prevBid hsS wsize hblkS pblkR m9 ss by
    refine ⟨dw.headBid, dw.prevBid, hsS, wsize, hblkS, pblkR, hPm9,
    ⟨wbits, hshS, dw.winBid, wblkW, s9, hwS, wb3, wb2, by omega, by omega, k2, k5, k3, hprwR, hpba pblkR hpbR',
      by omega, r_sh9, by omega, r_win9, hwin9.trans hwbW, by omega, fun j hj => hwbytesW j hj, by omega, by omega,
      hs9, hm9.2.2.1.trans (hm8.2.2.1.trans (hm7.2.2.1.trans hrw6)), by rw [hm9.1, hm8.1, hm7.1]; exact hsz6,
      by rw [hm9.2.2.2.2, hm8.2.2.2.2, hm7.2.2.2.2]; exact hba6,
      hne_sp, hne_sh, hne_ph, hne_sw, Ne.symm hne_wp, Ne.symm hne_wh⟩, by omega,
      ⟨r_hd9, r_pv9, (hN9 "hash_size" (by decide)).trans f3, (hN9 "w_size" (by decide)).trans rws, hPm9.2.2.2.2.2.1,
        hPm9.2.2.2.2.2.2.1⟩,
      ⟨insS, look - (ml - 1), (hN9 "insert" (by decide)).trans q13, hlk9, fun hle => ?_, by omega⟩, hHd⟩
    have h3l : 3 ≤ look := by omega
    exact hcl.2.2 h3l
  rcases hins with ⟨_, hm3, _⟩ | ⟨hlk3, oldHv, _, hpI⟩
  · -- no insert at `strstart` (`lookahead < 3`)
    obtain ⟨hvpc, _⟩ := hchain lvl mtS wsize hsS ss insS hlvl rmt rws f3 q5 q13
    have hV := hvpc (Or.inl (by omega))
    have hhd9' : m9.blocks dw.headBid = m.blocks dw.headBid := by rw [hhd9, hm3]
    have hpv9' : m9.blocks dw.prevBid = m.blocks dw.prevBid := by rw [hpv9, hm3]
    have hih_m : Sem.readVal prog.tags m dw.stBid (Int64.ofNat 128) (.int .u32) =
        some (.int .u32 (BitVec.ofNat 32 ihS)) := by
      obtain ⟨_, h1⟩ := readVal_u32_of_readNatField?_schema hok rfl
        (fd := ⟨"ins_h", 128, .typedef "uInt" (.int .u32), 4, 4⟩) rfl rfl f1
      simpa [Sem.readVal, CTy.unqual] using h1
    have hihlt : ihS < 2 ^ 32 := (readVal_u32_of_readNatField?_schema hok rfl
      (fd := ⟨"ins_h", 128, .typedef "uInt" (.int .u32), 4, 4⟩) rfl rfl f1).1
    refine ⟨r_pv9, r_hd9, r_hm9, r_wm9, ⟨s9, hs9⟩, ⟨hblkS, hhd9'.trans hmbS, BlockMetaEq.refl _⟩,
      ⟨pblkR, hpv9'.trans hpbR', BlockMetaEq.refl _⟩, NonPtrBytes.congr_block hpv9' hpnp,
      dbD4_HG.congr hhd9' hpv9' ⟨dbM2_vpc_succ hV, fun i hi => ?_⟩,
      ⟨ihS, readNatField?_of_readVal_u32_bl hok (fld := "ins_h")
        (fd := ⟨"ins_h", 128, .typedef "uInt" (.int .u32), 4, 4⟩) rfl rfl
        (by rw [hih93, hm3]; exact hih_m) hihlt, g7⟩⟩
    obtain ⟨hv1, hr1, hle1⟩ := hV.1 i hi
    obtain ⟨hv2, hr2, hlt2⟩ := hrdS i hi
    rw [hr1] at hr2
    have e := dbD4_u16_inj hr2
    subst e
    exact ⟨hv1, hr1, Or.inr (by omega), hlt2⟩
  · -- the `INSERT_STRING` at `strstart` ran (`lookahead ≥ 3`)
    obtain ⟨wm, hm, pb, hb, pblk, hblk, W, I, m1, m2, blkP, blkH, hwm, hhm, hpv, hhd, hpb, hhb, hW, hbm, hrd1, hold, hI,
      hpb2, hbwP, hmmP, hrdP, hothP, hhb3, hbwH, hmmH, hrdH, hothH⟩ := hpI
    have epb : pb = dw.prevBid := by
      have := Option.some.inj (hpv.symm.trans r6'); injection this
    have ehb : hb = dw.headBid := by
      have := Option.some.inj (hhd.symm.trans f6'); injection this
    subst epb ehb
    have ehblk : hblkS = hblk := Option.some.inj (hmbS.symm.trans hhb)
    subst ehblk
    have epblk : pblkR = pblk := Option.some.inj (hpbR'.symm.trans hpb)
    subst epblk
    have ewm : wmask = wm := Option.some.inj (rwm.symm.trans hwm)
    have ehm : hmS = hm := Option.some.inj (f4.symm.trans hhm)
    subst ewm ehm
    have hins0 : readNatField? prog.tags m (.ptr dw.stBid 0) "internal_state" "insert" = some 0 := by
      rw [← hcl.2.2 hlk3]; exact q13
    have hImod : I = ss % wsize := by
      rw [hI, wb4, wb3]
      first | exact Nat.and_two_pow_sub_one_eq_mod _ _ | exact Nat.and_pow_two_sub_one_eq_mod _ _
    have r_ih9 : readNatField? prog.tags m9 (.ptr dw.stBid 0) "internal_state" "ins_h" = some W.toNat := by
      refine readNatField?_of_readVal_u32_bl hok (fld := "ins_h")
        (fd := ⟨"ins_h", 128, .typedef "uInt" (.int .u32), 4, 4⟩) rfl rfl ?_ W.isLt
      rw [hih93, readVal_eq_of_blocks_eq prog.tags ((hmmH.2.1 _ hne_sh).trans (hmmP.2.1 _ hne_sp)),
        BitVec.ofNat_toNat, BitVec.setWidth_eq]
      exact hrd1
    have hhs1 : 1 ≤ hsS := by rw [g3]; exact Nat.one_le_two_pow
    have hWlt : W.toNat < hsS := Nat.lt_of_le_of_lt hW (by rw [g4]; exact Nat.sub_lt hhs1 Nat.one_pos)
    have hss16 : ss < 65536 := by omega
    have hss2w : ss < 2 * wsize := by omega
    have hlv0 : lvl ≠ 0 := by omega
    exact dbD4_P_init (m7 := m9) hinv hlvl hlv0 rmt f3 rws q5 hins0 hwpos hss16 hss2w hWlt
      hImod hne_sp hne_sh hne_ph hhb k3 hpb hpszR hpnp hbm hold hpb2 hbwP hmmP hrdP hothP hhb3 hbwH hmmH hrdH
      hothH hhd9 hpv9 r_pv9 r_hd9 r_hm9 r_wm9 ⟨s9, hs9⟩ r_ih9

/-- `deflate_slow` against the frozen types, with the pending-match distance and the insert-loop entry
facts discharged (the latter under the narrowed horizon `dbM2_SlowHorizon`). -/
noncomputable def dbM2_deflateSlowSpec2 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (hLmEff : DeflateBlocks.dbM18_LmByteEffect prog gEnv m0 os0)
    (hHor : dbM2_SlowHorizon prog gEnv m0 os0)
    (hFl : dbH2_PrevFlushVCS prog gEnv m0 os0 userExt (fillWindowSpec2_closed h userExt)
      (dbL_tfb h userExt) (dbL_fp h userExt) (longestMatchSpec2 h userExt))
    (hMa : dbP6_SlowMaArmVCS prog gEnv m0 os0 userExt (fillWindowSpec2_closed h userExt)
      (dbL_tfb h userExt) (dbL_fp h userExt) (longestMatchSpec2 h userExt)
      (dbH2_insInv prog) (dbH2_insMeas prog.tags))
    (hLv : dbG6_SlowLevelClause prog gEnv m0 os0)
    (hI2 : dbG6_ElseI2Slack prog gEnv m0 os0)
    (hEI : dbA2_SlowEntryI2 prog gEnv m0 os0) :
    FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) deflateTU_fn_deflate_slow
      (dbTF_SlowPreOld prog gEnv m0 os0) (dbA1_FrozenBlockPostO prog gEnv m0 os0) :=
  dbM2_deflateSlowSpec h userExt hLmEff (dbM2_loopEntry_holds h hHor) hFl hMa hLv hI2 hEI

end Zlib.Proof

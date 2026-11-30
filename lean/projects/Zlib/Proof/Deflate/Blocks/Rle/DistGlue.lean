import Zlib.Proof.Deflate.Blocks.Rle.TallyDist4
import Zlib.Proof.Deflate.Blocks.EmitD
import Zlib.Proof.Deflate.Blocks.TallyDist
import Zlib.Proof.Deflate.Blocks.HuffEmit
import Zlib.Proof.Deflate.Blocks.HuffEmitVC
import Zlib.Proof.Deflate.Blocks.Tally

/-!
# `deflate_rle` match arm: the emission glue (`RleDistEmitGlue`)
(`Zlib.Proof.DeflateBlocksRleDistGlue`)
-/

namespace Zlib.Proof

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate
open Zlib.Proof.TreesCore Zlib.Proof.TreesBuild Zlib.Proof.TreesTallyDetect

set_option maxRecDepth 200000
set_option maxHeartbeats 1600000

def DistEmitMod (cc : Nat) (i : Nat) : Prop := HuffEmitMod cc i ∨ (2504 ≤ i ∧ i < 2506)

theorem distEmit_fields_disjoint :
    internalStateSchema.fields.all (fun f =>
      decide (f.name ∈ (["match_length", "lookahead", "strstart", "sym_next", "dyn_ltree", "dyn_dtree"] : List String)) ||
      decide (f.off + f.sz ≤ 160) || (decide (164 ≤ f.off) && decide (f.off + f.sz ≤ 172)) ||
      (decide (176 ≤ f.off) && decide (f.off + f.sz ≤ 180)) ||
      (decide (184 ≤ f.off) && decide (f.off + f.sz ≤ 212)) ||
      (decide (2748 ≤ f.off) && decide (f.off + f.sz ≤ 5900)) || decide (5904 ≤ f.off)) = true := by
  decide

theorem distEmit_field_untouched {fld : String} {cc : Nat} (hcc : cc < 573)
    (hnf : fld ∉ (["match_length", "lookahead", "strstart", "sym_next", "dyn_ltree", "dyn_dtree"] : List String)) :
    ∀ fd ∈ internalStateSchema.fields, fd.name = fld → ∀ j < fd.sz, ¬ DistEmitMod cc (fd.off + j) := by
  intro fd hmem hname j hj hmod
  subst hname
  have := List.all_eq_true.mp distEmit_fields_disjoint fd hmem
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at this
  unfold DistEmitMod HuffEmitMod at hmod
  rcases this with ((((((h | h) | ⟨h1, h2⟩) | ⟨h1, h2⟩) | ⟨h1, h2⟩) | ⟨h1, h2⟩) | h)
  · exact hnf h
  all_goals omega

theorem length_code_nonneg_lt_rl (i : Nat) (hi : i < 256) :
    0 ≤ Zlib.Tables.treesH_vals__length_code[i]! ∧ Zlib.Tables.treesH_vals__length_code[i]! < 29 := by
  have hall : (List.range 256).all (fun k =>
      decide (0 ≤ Zlib.Tables.treesH_vals__length_code[k]! ∧ Zlib.Tables.treesH_vals__length_code[k]! < 29)) = true := by
    decide
  exact of_decide_eq_true (List.all_eq_true.mp hall i (List.mem_range.mpr hi))

theorem rlLIdx_eq {ml : Nat} (h3 : 3 ≤ ml) (h258 : ml ≤ 258) :
    Zlib.Tables.treesH_vals__length_code[(UInt8.ofNat (ml - 3)).toNat]!.toNat + 257 = rlLIdx ml ∧ rlLIdx ml < 286 := by
  obtain ⟨h0, h29⟩ := length_code_nonneg_lt_rl (ml - 3) (by omega)
  have e : (UInt8.ofNat (ml - 3)).toNat = ml - 3 := uint8_ofNat_toNat_bl (by omega)
  rw [e]
  unfold rlLIdx
  have : (BitVec.ofInt 8 Zlib.Tables.treesH_vals__length_code[ml - 3]!).toNat =
      Zlib.Tables.treesH_vals__length_code[ml - 3]!.toNat := by
    rw [BitVec.toNat_ofInt, show ((2 ^ 8 : Nat) : Int) = 256 from rfl, Int.emod_eq_of_lt h0 (by omega)]
  rw [this]; omega

theorem rleDistEmitGlue_holds {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) : RleDistEmitGlue prog gEnv m0 os0 := by
  intro s0 r m ma m5 os n ml stBid flush sbX soffX dwX litBuf sn se oldL oldD look ss bfv hl1 hl2 hr0 hs0 hmid
    hbm hrd h3 h258 hstX hinvX hlb hsn hse hlk hss hmlk hss1 hrdLm hrdDm htbm hsn5 hrdL5 hrdD5 hbytes hbfv_prop
    m3 hbm3 r1 r2 r3
  have hok := internalStateLayoutOK_of_init h
  have hcs := internalStateSchemaComplete_of_init h
  obtain ⟨hos, hs0', hregs, ⟨vbf, hbf⟩, stBid', flush', hl1', hl2', hpre, hcomp, ⟨look', hlk', hlk1⟩, hmeas, _,
    htyM, -⟩ := id hmid
  rw [hl1] at hl1'; rw [hl2] at hl2'
  simp only [Option.some.injEq, Prod.mk.injEq, Val.ptr.injEq, Val.int.injEq, heq_eq_eq, true_and,
    and_true] at hl1' hl2'
  subst hl1' hl2'
  dsimp only at hos hs0' hregs hbf hpre hcomp hlk' hmeas
  have hs_r : r.lookup "s" = some (.ptr stBid 0, huffSPtrTy) := (hregs "s" (by decide)).trans hl1
  have hpre' := hpre
  rcases hpre' with ⟨⟨⟨hlibm, sPtr, flp, strmPtr, sb, soff, dw, nI, nO, aI, aO, hargs, hsp, hstrmp, _, _,
      _, hinv, hstatusA2, _, _, _, _, hpend, hsb, _, _, _, _, r_ai, _, _, _, _, _, _⟩, sP2, fl2, lvl, hargs2, hlvl, hlvl0, hma⟩,
      stB3, fl3, hargs3, hx⟩
  subst hsp hstrmp
  have hst : stBid = dw.stBid := by
    simp only [List.cons.injEq, Val.ptr.injEq, and_true] at hargs; exact hargs.1
  subst hst
  have e3 := (List.cons.inj hargs3).1
  injection e3 with e3a _
  subst e3a
  obtain ⟨rfl, -⟩ := List.cons.inj hargs2
  have hdw : dw = dwX := (deflateWitness_eq_of_inv hinvX hinv hstX.symm).symm
  subst hdw
  have elk : look' = look := Option.some.inj (hlk'.symm.trans hlk)
  subst look'
  -- reads at `m`
  rcases hinv.1.2.2.2.2.2.2.2.2.2.2.2.2.1 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      bsS, mlS, _, _, ssS, _, lkS, _, _, _, _, _, _, _, _, _, q1, q2, _, _, q5, _, q7, _⟩
  rcases hinv.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1 with ⟨lbS, _, _, _, snS, seS, _, _, _, _, _, _, pblkS,
      rlb, _, _, _, _, _, r7, r8, _, _, _, _, _, _, k1, _, _, k4, k5, _, _, _, _, _, _, _,
      pb1, _, _, _, _, _, pb7⟩
  have e1 : lbS = litBuf := Option.some.inj (rlb.symm.trans hlb)
  have e2 : snS = sn := Option.some.inj (r7.symm.trans hsn)
  have e4 : seS = se := Option.some.inj (r8.symm.trans hse)
  subst e1 e2 e4
  obtain ⟨sblk0, hsb0, hk0, hrw0, hsz0, hal0⟩ := hinv.1.2.1
  have hroom : snS + 3 ≤ seS := hx.2.1 snS seS r7 r8
  have hnd := hinv.1.1
  simp only [DeflateWitness.ownedList, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
    not_or] at hnd
  have hsb' := hsb
  simp only [DeflateWitness.ownedList, List.mem_cons, List.not_mem_nil, or_false, not_or] at hsb'
  have hne := DeflateStateInvCore.stBid_ne_pbufBid hinv.1
  obtain ⟨hlcE, hlidx⟩ := rlLIdx_eq h3 h258
  have hlidx573 : rlLIdx ml < 573 := by omega
  -- composed footprint `m → m3`
  have T := ((TwoBlkMut.of_blkMut1 hne hbm).trans htbm).trans (TwoBlkMut.of_blkMut1 hne hbm3)
  have Tt : TwoBlkMut m m3 dw.stBid dw.pbufBid (DistEmitMod (rlLIdx ml))
      (fun i => lbS + snS ≤ i ∧ i < lbS + snS + 3) :=
    T.mono (fun i hi => by
        unfold DistEmitMod HuffEmitMod
        rcases hi with (h1 | h1 | h1 | h1) | h1 | h1 | h1 <;> omega)
      (fun i hi => by rcases hi with (h1 | h1) | h1 <;> first | exact h1.elim | exact h1)
  have hpb0m : m.blocks dw.pbufBid = some pblkS := pb1
  have hrfE : ∀ fld, fld ∉ (["match_length", "lookahead", "strstart", "sym_next", "dyn_ltree", "dyn_dtree"] : List String) →
      readField? prog.tags m3 (.ptr dw.stBid 0) "internal_state" fld =
        readField? prog.tags m (.ptr dw.stBid 0) "internal_state" fld :=
    fun fld hnf => Tt.readField?1_unchanged hok hcs hsb0
      (fun fd hmem hname j hj => distEmit_field_untouched hlidx573 hnf fd hmem hname j hj)
  have hnE : ∀ fld, fld ∉ (["match_length", "lookahead", "strstart", "sym_next", "dyn_ltree", "dyn_dtree"] : List String) →
      readNatField? prog.tags m3 (.ptr dw.stBid 0) "internal_state" fld =
        readNatField? prog.tags m (.ptr dw.stBid 0) "internal_state" fld :=
    fun fld hf => by unfold readNatField?; rw [hrfE fld hf]
  have hiE : ∀ fld, fld ∉ (["match_length", "lookahead", "strstart", "sym_next", "dyn_ltree", "dyn_dtree"] : List String) →
      readIntField? prog.tags m3 (.ptr dw.stBid 0) "internal_state" fld =
        readIntField? prog.tags m (.ptr dw.stBid 0) "internal_state" fld :=
    fun fld hf => by unfold readIntField?; rw [hrfE fld hf]
  have hRv : ∀ (off : Nat) (ty : CTy), off < 2 ^ 63 → (∀ j < sizeofTy prog.tags ty, ¬ DistEmitMod (rlLIdx ml) (off + j)) →
      Sem.readVal prog.tags m3 dw.stBid (Int64.ofNat off) ty = Sem.readVal prog.tags m dw.stBid (Int64.ofNat off) ty :=
    fun off ty hlt hd => Tt.readVal1_nat_unchanged hsb0 hlt hd
  obtain ⟨s5, hs5, _, _⟩ := htbm.blk1Rel _ ((hbm.blkRel sblk0 hsb0).choose_spec.1)
  have h35 : ∀ (off : Nat) (ty : CTy), off < 2 ^ 63 →
      (∀ j < sizeofTy prog.tags ty, ¬ ((160 ≤ off + j ∧ off + j < 164) ∨ (172 ≤ off + j ∧ off + j < 176) ∨
        (180 ≤ off + j ∧ off + j < 184))) →
      Sem.readVal prog.tags m3 dw.stBid (Int64.ofNat off) ty = Sem.readVal prog.tags m5 dw.stBid (Int64.ofNat off) ty :=
    fun off ty hlt hd => hbm3.readVal_nat_unchanged hs5 hlt hd
  -- the changed fields at `m3`
  have hssml : ss + ml < 2 ^ 32 := by
    obtain ⟨wbits, wsize, _, winSize, _, _, _, _, _, w6, w7, _, w9, _, _, _, _, _, _, _, _, _, _, _, ssX, _, lkX,
      _, _, _, _, _, _, _, _, _, _, _, _, _, q5', _, q7', _, _, _, _, _, _, _, _, _, e2', _⟩ :=
      hinv.1.2.2.2.2.2.2.2.2.2.2.2.2.1
    have e5' : ssX = ss := Option.some.inj (q5'.symm.trans hss)
    have e7' : lkX = look := Option.some.inj (q7'.symm.trans hlk)
    have hpw : 2 ^ wbits ≤ 2 ^ 15 := Nat.pow_le_pow_right (by decide) w6
    omega
  have hlk32 : look < 2 ^ 32 := (readVal_u32_of_readNatField?_schema hok rfl
      (fd := ⟨"lookahead", 180, .typedef "uInt" (.int .u32), 4, 4⟩) rfl rfl hlk).1
  have hml6 : readNatField? prog.tags m3 (.ptr dw.stBid 0) "internal_state" "match_length" = some 0 :=
    readNatField?_of_readVal_u32_bl hok (fd := ⟨"match_length", 160, .typedef "uInt" (.int .u32), 4, 4⟩)
      rfl rfl r3 (by decide)
  have hlk6 : readNatField? prog.tags m3 (.ptr dw.stBid 0) "internal_state" "lookahead" = some (look - ml) :=
    readNatField?_of_readVal_u32_bl hok (fd := ⟨"lookahead", 180, .typedef "uInt" (.int .u32), 4, 4⟩)
      rfl rfl r1 (by omega)
  have hss6 : readNatField? prog.tags m3 (.ptr dw.stBid 0) "internal_state" "strstart" = some (ss + ml) :=
    readNatField?_of_readVal_u32_bl hok (fd := ⟨"strstart", 172, .typedef "uInt" (.int .u32), 4, 4⟩)
      rfl rfl r2 hssml
  have hsn6 : readNatField? prog.tags m3 (.ptr dw.stBid 0) "internal_state" "sym_next" = some (snS + 3) := by
    refine readNatField?_of_readVal_u32_bl hok fd_sym_next rfl ?_ (by omega)
    rw [h35 5900 _ (by decide) (fun j hj hP => by
      rw [sizeofTy_int] at hj; dsimp only [IntKind.bytes, IntKind.bits] at hj; omega)]
    exact hsn5
  have hfreqL : Sem.readVal prog.tags m3 dw.stBid (Int64.ofNat (212 + 4 * rlLIdx ml)) (.int .u16) =
      some (.int .u16 (BitVec.ofNat 16 (oldL + 1))) := by
    rw [h35 _ _ (by omega) (fun j hj hP => by
      rw [sizeofTy_int] at hj; dsimp only [IntKind.bytes, IntKind.bits] at hj; omega)]
    simpa using hrdL5
  have hfreqD : Sem.readVal prog.tags m3 dw.stBid (Int64.ofNat (2504 + 4 * 0)) (.int .u16) =
      some (.int .u16 (BitVec.ofNat 16 (oldD + 1))) := by
    rw [h35 _ _ (by omega) (fun j hj hP => by
      rw [sizeofTy_int] at hj; dsimp only [IntKind.bytes, IntKind.bits] at hj; omega)]
    simpa using hrdD5
  -- frames for the emission lemmas
  obtain ⟨s6, hs6, hm6, _⟩ := Tt.blk1Rel sblk0 hsb0
  obtain ⟨p6, hp6, hmp6, hbp6⟩ := Tt.blk2Rel pblkS hpb0m
  have hsym_inv : DeflateSymTreeInv prog.tags m dw := hinv.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hsym_inv' := hsym_inv
  dsimp only [DeflateSymTreeInv] at hsym_inv'
  rcases hsym_inv' with ⟨lb_s, sn_s, _, _, pb_s, hlb_s, hsn_s, hol, hsl, hpb_s, hol0, hsl0, hsn_mod, _, _, _, _⟩
  rw [hlb, Option.some.injEq] at hlb_s; subst lb_s; rw [r7, Option.some.injEq] at hsn_s; subst sn_s
  rw [hpb0m, Option.some.injEq] at hpb_s; subst pb_s
  subst hol0 hsl0
  have hb4 := hbytes p6 ((hbm3.otherEq _ (Ne.symm hne)).symm.trans hp6)
  have hsym2 : DeflateSymTreeInv prog.tags m3 dw := by
    refine deflateSymTreeInv_tally_dist (b0 := UInt8.ofNat 1) (b1 := UInt8.ofNat 0) (b2 := UInt8.ofNat (ml - 3))
      (lcode := rlLIdx ml) (dcode := 0) hsym_inv hlb r7 hpb0m
      ((hnE _ (by decide)).trans hlb) hsn6 ((hnE _ (by decide)).trans hol) ((hnE _ (by decide)).trans hsl) hp6
      (fun j hj => hbp6 _ (by omega)) hb4.1 hb4.2.1 hb4.2.2 (by decide) (by decide) hlcE hlidx (by decide) (by decide)
      (fun i hi hne' => hRv _ _ (by omega) (fun j hj hP => by
        rw [sizeofTy_int] at hj; dsimp only [IntKind.bytes, IntKind.bits] at hj; unfold DistEmitMod HuffEmitMod at hP
        omega))
      (fun v hv => ?_)
      (fun i hi hne' => hRv _ _ (by omega) (fun j hj hP => by
        rw [sizeofTy_int] at hj; dsimp only [IntKind.bytes, IntKind.bits] at hj; unfold DistEmitMod HuffEmitMod at hP
        omega))
      (fun v hv => ?_)
      (fun i hi => hRv _ _ (by omega) (fun j hj hP => by
        rw [sizeofTy_int] at hj; dsimp only [IntKind.bytes, IntKind.bits] at hj; unfold DistEmitMod HuffEmitMod at hP
        omega))
    · rw [Nat.add_zero] at hrdLm
      rw [hrdLm] at hv
      have hv2 := eq_of_heq (Val.int.inj (Option.some.inj hv)).2
      subst hv2
      rw [hfreqL, bv16_ofNat_succ]
    · rw [hrdDm] at hv
      have hv2 := eq_of_heq (Val.int.inj (Option.some.inj hv)).2
      subst hv2
      rw [hfreqD, bv16_ofNat_succ]
  have hst2 : HeapRwBlock m3 dw.stBid 5968 8 :=
    ⟨s6, hs6, hm6.2.2.2.1.trans hk0, hm6.2.2.1.trans hrw0, by rw [hm6.1]; exact hsz0, by rw [hm6.2.1]; exact hal0⟩
  have hsb6 : m3.blocks sb = m.blocks sb := Tt.otherEq sb hsb'.1 hsb'.2.2.2.2
  have hcore : DeflateStateInvCore prog.tags gEnv m3 (.ptr sb soff) dw := by
    refine deflateStateInvCore_emitD (k := ml) (lc := rlLIdx ml) (dc := 0) hinv.1 hinv.2.2.1 hsb6
      (Tt.otherEq _ (Ne.symm hnd.1.1) hnd.2.1.2.2) (Tt.otherEq _ (Ne.symm hnd.1.2.1) hnd.2.2.1.2)
      (Tt.otherEq _ (Ne.symm hnd.1.2.2.1) hnd.2.2.2.1) hst2 hrfE hml6 hlk hlk6 hss hss6 r7 hsn6 r8 hroom hmlk
      (fun bks hb => by obtain ⟨_, hmX, _, _, this⟩ := hx.2.2.1 ss bks snS seS hss hb r7 r8; have := Option.some.inj (hmX.symm.trans hma); push_cast; omega)
      hlvl hlvl0 hpend (fun pblk hp => ?_) hlidx573
      (fun off h1 h2 ty hsz => hRv off ty (by omega) (fun j hj hP => by unfold DistEmitMod HuffEmitMod at hP; omega))
      (fun i hi hne' => hRv _ _ (by omega) (fun j hj hP => by
        rw [sizeofTy_int] at hj; dsimp only [IntKind.bytes, IntKind.bits] at hj; unfold DistEmitMod HuffEmitMod at hP
        omega))
      (fun i hi => hRv _ _ (by omega) (fun j hj hP => by
        rw [sizeofTy_int] at hj; dsimp only [IntKind.bytes, IntKind.bits] at hj; unfold DistEmitMod HuffEmitMod at hP
        omega))
      ⟨_, hfreqL⟩ (by decide)
      (fun i hi hne' => hRv _ _ (by omega) (fun j hj hP => by
        rw [sizeofTy_int] at hj; dsimp only [IntKind.bytes, IntKind.bits] at hj; unfold DistEmitMod HuffEmitMod at hP
        omega))
      (fun i hi => hRv _ _ (by omega) (fun j hj hP => by
        rw [sizeofTy_int] at hj; dsimp only [IntKind.bytes, IntKind.bits] at hj; unfold DistEmitMod HuffEmitMod at hP
        omega))
      ⟨_, hfreqD⟩ hsym2
    rw [hpb0m, Option.some.injEq] at hp; subst hp
    refine ⟨p6, hp6, hmp6.2.2.2.1, hmp6.2.2.1, hmp6.1, hmp6.2.1, fun lb hlb' j hj => ?_⟩
    have elb : lb = lbS := Option.some.inj (hlb'.symm.trans hlb)
    subst elb
    by_cases hjs : j < snS
    · rw [hbp6 _ (by omega)]; exact pb7 j hjs
    · by_cases hj0 : j = snS
      · subst hj0; exact ⟨_, hb4.1⟩
      · by_cases hj1 : j = snS + 1
        · subst hj1; exact ⟨_, by rw [← Nat.add_assoc]; exact hb4.2.1⟩
        · have hj2 : j = snS + 2 := by omega
          subst hj2; exact ⟨_, by rw [← Nat.add_assoc]; exact hb4.2.2⟩
  have hinv6 : DeflateStateInv prog.tags gEnv m3 (.ptr sb soff) dw :=
    deflateStateInv_emitD hinv hcore hrfE (Tt.otherEq _ (Ne.symm hnd.1.2.2.1) hnd.2.2.2.1) q2 hml6 hlk hlk6 hss hss6
      hma hlvl hlvl0 hx.1
  obtain ⟨pbk, hpbk, hpk0, _⟩ := hinv.1.owned_heap dw.pbufBid (by simp [DeflateWitness.ownedList])
  rw [hpb0m, Option.some.injEq] at hpbk; subst hpbk
  have hlib6 : LibGlobalsOk prog gEnv m0 os0 m3 os := Tt.libGlobalsOk hsb0 hk0 hpb0m hpk0 hlibm
  obtain ⟨hstep, hFP, hP2⟩ := emit_step_and_pre2D (k := ml) hpre hlib6
    (fun sb' soff' dw' hst' hinv' => by
      have := deflateWitness_eq_of_inv hinv hinv' hst'.symm; subst this
      exact Tt.to_localEffect hsb0 hpb0m)
    (fun sb' soff' dw' hst' hinv' => by
      have := deflateWitness_eq_of_inv hinv hinv' hst'.symm; subst this
      have es := hinv.1.2.2.2.2.2.2.2.1.symm.trans hinv'.1.2.2.2.2.2.2.2.1
      simp only [Option.some.injEq, Val.ptr.injEq] at es
      obtain ⟨rfl, rfl⟩ := es
      exact hinv6)
    hrfE hlk hlk6 hss hss6 r7 hsn6 r8 (by omega) hmlk h258
  have hstrm_m := hinv.1.2.2.2.2.2.2.2.1
  have hai6 : readNatField? prog.tags m3 (.ptr sb soff) "z_stream_s" "avail_in" = some aI :=
    (readNatField?_congr_block _ hsb6).trans r_ai
  have hmeasE : blockLoopMeas prog.tags { regs := r, stack := [], mem := m, os := os } = look + aI :=
    blockLoopMeas_eq hs_r hlk hstrm_m r_ai
  have hs_rB : (r.set "bflush" (.int .i32 bfv) (.int .i32)).lookup "s" = some (.ptr dw.stBid 0, huffSPtrTy) :=
    (RegEnv.lookup_set_ne r _ _ (by decide)).trans hs_r
  have hmeas6 : blockLoopMeas prog.tags
      { regs := r.set "bflush" (.int .i32 bfv) (.int .i32), stack := [], mem := m3, os := os } = (look - ml) + aI :=
    blockLoopMeas_eq hs_rB hlk6 ((hrfE _ (by decide)).trans hstrm_m) hai6
  have hos0 : os = s0.os := hos
  refine ⟨hos, hs0', fun x hx' => (RegEnv.lookup_set_ne r _ _ (fun e => hx' (by rw [← e]; decide))).trans (hregs x hx'),
    dw.stBid, flush, bfv, hl1, hl2, RegEnv.lookup_set_eq _ hbf, hFP,
    blockPostComposes_step hcomp (hos0 ▸ hpre) (hos0 ▸ hstep), by omega, fun hz => hP2 ?_, fun hnz => ?_,
    scratchTyped_set htyM hbf, dbK3_G_of_ne (by decide)⟩
  · have : ¬ (snS + 3 = seS) := fun hq => (hbfv_prop.mpr hq) hz
    omega
  · refine ⟨⟨snS + 3, hsn6, by omega⟩, ?_⟩
    obtain ⟨lf, hlf1, hlf2⟩ := hx.1
    exact ⟨⟨lf, (hiE _ (by decide)).trans hlf1, hlf2⟩,
      dbA2_loopX_emit hx.2.2.2.2 (fun fld hm => hrfE fld (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with rfl | rfl | rfl | rfl | rfl <;> decide)) r7 hsn6 hss hss6 (by omega) hma hstatusA2⟩

/-- `deflate_rle` with the finished callees: closed (no `HdrSmallObl` since the Trees merge). -/
noncomputable def deflateRleSpec_full {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    :
    FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) deflateTU_fn_deflate_rle
      (DeflateFastPre2 prog gEnv m0 os0) (dbA1_FrozenBlockPostO prog gEnv m0 os0) :=
  deflateRleSpec_closedAll10 h userExt (rleDistEmitGlue_holds h)

end Zlib.Proof

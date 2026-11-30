import Zlib.Proof.Deflate.Blocks.Slow.S2J
import Zlib.Proof.Deflate.WinBase
import Zlib.Proof.Deflate.Blocks.Slow.ElseMem

/-!
# `ValidPrevChain` at the insertion position (`Zlib.Proof.DeflateBlocksSlowS2K`)

At the lazy-literal arm's `FLUSH_BLOCK_ONLY` the `INSERT_STRING` of this iteration has written `strstart` into a
head bucket while `strstart` is not yet incremented; the (Lazy) chain clause asks `ValidPrevChain` with bound
`strstart`. `validPrevChain_insert_step` needs `1 ≤ ins`; `dbS2_vpc_insert0` is its `ins = 0` case.
-/

namespace Zlib.Proof

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate
open Zlib.Proof.TreesBuild

private theorem dbS2k_pos {tags : TypeEnv} {m : Mem}
    {headBid prevBid : BlockId} {hsize wsize bound p : Nat}
    (h : PrevReachable tags m headBid prevBid hsize wsize bound p) : 0 < p ∧ bound < p + wsize := by
  induction h with
  | head _ hp0 _ hhor _ => exact ⟨hp0, hhor⟩
  | step _ hp0 _ hhor _ _ => exact ⟨hp0, hhor⟩

private theorem dbS2k_lt {tags : TypeEnv} {m : Mem}
    {headBid prevBid : BlockId} {hsize wsize strstart str ins p : Nat}
    (hvpc : ValidPrevChain tags m headBid prevBid hsize wsize strstart)
    (hhd : ∀ i < hsize, ∃ hv : BitVec 16,
      Sem.readVal tags m headBid (Int64.ofNat (2 * i)) (.int .u16) = some (.int .u16 hv) ∧
      (hv.toNat = 0 ∨ hv.toNat + ins < strstart))
    (hsum : str + ins = strstart)
    (hpr : PrevReachable tags m headBid prevBid hsize wsize strstart p) :
    p < str := by
  induction hpr with
  | @head i hv hi hp0 _ _ hrv =>
    obtain ⟨hv0, hrv0, hlt0⟩ := hhd i hi
    rw [hrv] at hrv0; injection hrv0 with heq; injection heq with _ hbveq; subst hbveq
    omega
  | step hq _ _ _ hrv ih =>
    obtain ⟨pv0, hrv0, hlt0⟩ := hvpc.2 _ hq
    rw [hrv] at hrv0; injection hrv0 with heq; injection heq with _ hbveq; subst hbveq
    omega

private theorem dbS2k_mod {p str wsize : Nat}
    (hlt : p < str) (hdiff : str < p + wsize) : p % wsize ≠ str % wsize := by
  intro heq
  have hwpos : 0 < wsize := by omega
  have hd1 := Nat.div_add_mod p wsize
  have hd2 := Nat.div_add_mod str wsize
  rw [heq] at hd1
  have hle_div : p / wsize + 1 ≤ str / wsize :=
    Classical.byContradiction fun hgt => by
      have heq_div : str / wsize ≤ p / wsize := by omega
      have hmul : wsize * (str / wsize) ≤ wsize * (p / wsize) := Nat.mul_le_mul_left wsize heq_div
      omega
  have hmul : wsize * (p / wsize + 1) ≤ wsize * (str / wsize) := Nat.mul_le_mul_left wsize hle_div
  rw [Nat.mul_add, Nat.mul_one] at hmul
  omega

theorem dbS2_vpc_insert0 {tags : TypeEnv} {m m' : Mem}
    {headBid prevBid : BlockId} {hsize wsize str insH : Nat} {oldHv : BitVec 16}
    (hinsH : insH < hsize) (hwpos : 0 < wsize)
    (hstr16 : str < 65536)
    (hold_rd : Sem.readVal tags m headBid (Int64.ofNat (2 * insH)) (.int .u16) = some (.int .u16 oldHv))
    (hnew_hd : Sem.readVal tags m' headBid (Int64.ofNat (2 * insH)) (.int .u16) =
      some (.int .u16 (BitVec.ofNat 16 str)))
    (hoth_hd : ∀ i < hsize, i ≠ insH →
      Sem.readVal tags m' headBid (Int64.ofNat (2 * i)) (.int .u16) =
        Sem.readVal tags m headBid (Int64.ofNat (2 * i)) (.int .u16))
    (hnew_pv : Sem.readVal tags m' prevBid (Int64.ofNat (2 * (str % wsize))) (.int .u16) =
      some (.int .u16 oldHv))
    (hoth_pv : ∀ j < wsize, j ≠ str % wsize →
      Sem.readVal tags m' prevBid (Int64.ofNat (2 * j)) (.int .u16) =
        Sem.readVal tags m prevBid (Int64.ofNat (2 * j)) (.int .u16))
    (hvpc : ValidPrevChain tags m headBid prevBid hsize wsize str)
    (hhd : ∀ i < hsize, ∃ hv : BitVec 16,
      Sem.readVal tags m headBid (Int64.ofNat (2 * i)) (.int .u16) = some (.int .u16 hv) ∧
      (hv.toNat = 0 ∨ hv.toNat < str)) :
    ValidPrevChain tags m' headBid prevBid hsize wsize str := by
  have hsum : str + 0 = str := rfl
  have hhd0 : ∀ i < hsize, ∃ hv : BitVec 16,
      Sem.readVal tags m headBid (Int64.ofNat (2 * i)) (.int .u16) = some (.int .u16 hv) ∧
      (hv.toNat = 0 ∨ hv.toNat + 0 < str) := fun i hi => by
    obtain ⟨hv, h1, h2⟩ := hhd i hi; exact ⟨hv, h1, by omega⟩
  have hstr_nat : (BitVec.ofNat 16 str).toNat = str := by
    simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hstr16]
  have hold_bound : oldHv.toNat = 0 ∨ oldHv.toNat < str := by
    obtain ⟨hv0, hrv0, hb0⟩ := hhd insH hinsH
    rw [hold_rd] at hrv0; injection hrv0 with h1; injection h1 with _ h2; subst h2; exact hb0
  have hhd' : ∀ i < hsize, ∃ hv : BitVec 16,
      Sem.readVal tags m' headBid (Int64.ofNat (2 * i)) (.int .u16) = some (.int .u16 hv) ∧
      hv.toNat ≤ str := by
    intro i hi
    by_cases heq : i = insH
    · subst heq; exact ⟨BitVec.ofNat 16 str, hnew_hd, by rw [hstr_nat]; omega⟩
    · obtain ⟨hv, hrv, hb⟩ := hhd i hi
      exact ⟨hv, (hoth_hd i hi heq).trans hrv, by omega⟩
  have hreach_inv : ∀ p, PrevReachable tags m' headBid prevBid hsize wsize str p →
      PrevReachable tags m headBid prevBid hsize wsize str p ∨ p = str := by
    intro p hpr
    induction hpr with
    | @head i hv hi hp0 hle hhor hrv =>
      by_cases heq : i = insH
      · subst heq; rw [hnew_hd] at hrv
        injection hrv with h1; injection h1 with _ h2; subst h2
        exact Or.inr hstr_nat
      · rw [hoth_hd i hi heq] at hrv
        exact Or.inl (.head hi hp0 hle hhor hrv)
    | @step q pv hq hp0 hle hhor hrv ih =>
      rcases ih with hq_old | rfl
      · have hq_lt : q < str := dbS2k_lt hvpc hhd0 hsum hq_old
        have hq_hor : str < q + wsize := (dbS2k_pos hq_old).2
        have hmod_ne : q % wsize ≠ str % wsize := dbS2k_mod hq_lt (by omega)
        rw [hoth_pv (q % wsize) (Nat.mod_lt q hwpos) hmod_ne] at hrv
        exact Or.inl (.step hq_old hp0 hle hhor hrv)
      · rw [hnew_pv] at hrv
        injection hrv with h1; injection h1 with _ h2; subst h2
        exact Or.inl (.head hinsH hp0 hle hhor hold_rd)
  refine ⟨fun i hi => ?_, fun p hpr => ?_⟩
  · obtain ⟨hv, hrv, hb⟩ := hhd' i hi
    exact ⟨hv, hrv, by omega⟩
  · have hp_pos := (dbS2k_pos hpr).1
    rcases hreach_inv p hpr with hp_old | rfl
    · have hp_lt : p < str := dbS2k_lt hvpc hhd0 hsum hp_old
      have hp_hor : str < p + wsize := (dbS2k_pos hp_old).2
      have hmod_ne : p % wsize ≠ str % wsize := dbS2k_mod hp_lt (by omega)
      obtain ⟨pv, hrv, hlt⟩ := hvpc.2 p hp_old
      exact ⟨pv, (hoth_pv (p % wsize) (Nat.mod_lt p hwpos) hmod_ne).trans hrv, hlt⟩
    · exact ⟨oldHv, hnew_pv, by omega⟩

/-- The chain clause at `strstart` after the arm entry's optional `INSERT_STRING` (bound `strstart`, not
`strstart + 1` as in `dbG3_stage`). -/
theorem dbS2_stage_vpc {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) {m m3 : Mem} {os : OSState} {sb : BlockId} {soff : Int64}
    {dw : DeflateWitness} {lvl : Int} {look ss hv mt hs ws ins : Nat}
    (hinv : DeflateStateInv prog.tags gEnv m (.ptr sb soff) dw)
    (hlib : LibGlobalsOk prog gEnv m0 os0 m os)
    (hlvl : readIntField? prog.tags m (.ptr dw.stBid 0) "internal_state" "level" = some lvl) (hlvl0 : 0 < lvl)
    (hmt : readNatField? prog.tags m (.ptr dw.stBid 0) "internal_state" "matches" = some mt)
    (hhs : readNatField? prog.tags m (.ptr dw.stBid 0) "internal_state" "hash_size" = some hs)
    (hws : readNatField? prog.tags m (.ptr dw.stBid 0) "internal_state" "w_size" = some ws)
    (hss : readNatField? prog.tags m (.ptr dw.stBid 0) "internal_state" "strstart" = some ss)
    (hlk : readNatField? prog.tags m (.ptr dw.stBid 0) "internal_state" "lookahead" = some look)
    (hlk1 : 1 ≤ look)
    (hins : readNatField? prog.tags m (.ptr dw.stBid 0) "internal_state" "insert" = some ins)
    (hFHB : FastHeadBound prog.tags m dw)
    (hrel : SlowInsRel prog m dw.stBid look ss hv m3) :
    ValidPrevChain prog.tags m3 dw.headBid dw.prevBid hs ws ss := by
  have hok := internalStateLayoutOK_of_init h
  rcases hinv.1.2.2.2.2.2.2.2.2.2.2.2.2.1 with ⟨wbits, wsize, wmask, winSize, _, rws, rwm, _, _, wb2, wb3, wb4, wb5,
    _, _, r6', hpbR, _, hpnp, hhash, hpos⟩
  obtain ⟨ihS, hbits, hsS, hmS, hshS, hblkS, f1, f2, f3, f4, f5, g1, g2, g3, g4, g5, g6, g7, f6', hmbS, k1, k2, k3,
    k4, k5, hrdS⟩ := hhash
  obtain ⟨bsS, mlS, pmS, maS, ssS, msS, lkS, plS, _, _, _, _, insS, _, hwS, wblk,
    q1, q2, q3, q4, q5, q6, q7, q8, _, _, _, _, q13, _, q15, c1, c2, _⟩ := hpos
  have e5 : ssS = ss := Option.some.inj (q5.symm.trans hss)
  have e7 : lkS = look := Option.some.inj (q7.symm.trans hlk)
  have ews : wsize = ws := Option.some.inj (rws.symm.trans hws)
  have ehs : hsS = hs := Option.some.inj (f3.symm.trans hhs)
  have eins : insS = ins := Option.some.inj (q13.symm.trans hins)
  subst e5 e7 ews ehs eins
  have hpwb : 2 ^ wbits ≤ 2 ^ 15 := Nat.pow_le_pow_right (by decide) wb2
  have hpw1 : 0 < 2 ^ wbits := Nat.two_pow_pos _
  have hpw2 : 0 < 2 ^ hbits := Nat.two_pow_pos _
  have hss16 : ssS < 65536 := by omega
  have hnd := hinv.1.1
  simp only [DeflateWitness.ownedList, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
    not_or] at hnd
  have hne_sp : dw.stBid ≠ dw.prevBid := hnd.1.2.1
  have hne_sh : dw.stBid ≠ dw.headBid := hnd.1.2.2.1
  have hne_ph : dw.prevBid ≠ dw.headBid := hnd.2.2.1.1
  obtain ⟨sblk0, hsb0, hk0, _, _, _⟩ := hinv.1.2.1
  rcases hrel with ⟨hl3, rfl, rfl⟩ | ⟨hl3, oldHv, rfl, hpost⟩
  · -- no insert
    obtain ⟨hh1, _⟩ := hinv.2.2.1.1 lvl mt hsS wsize ssS insS hlvl hmt hhs hws hss hins
    rcases hinv.1 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hchain, _⟩
    obtain ⟨c2', _⟩ := hchain lvl mt wsize hsS ssS insS hlvl hmt hws hhs hss hins
    have hvc := c2' (Or.inl (by omega))
    have hstr : ∀ i < hsS, ∀ x : BitVec 16,
        Sem.readVal prog.tags m3 dw.headBid (Int64.ofNat (2 * i)) (.int .u16) = some (.int .u16 x) →
        x.toNat = 0 ∨ x.toNat < ssS := fun i hi x hx => by
      obtain ⟨y, hy, hc⟩ := hh1 (Or.inl (by omega)) i hi
      rw [hy] at hx
      have := dbD4_u16_inj hx
      subst this
      omega
    exact hvc
  · -- `INSERT_STRING` at `strstart`
    rcases hinv.1.2.2.2.2.2.2.2.2.2.2.2.1 with ⟨_, _, lastFlushS, levelS, strategyS, _, _, _, r3l, r5l, _, _, r6l, _, _⟩
    have hins0 : insS = 0 :=
      (hinv.2.1.2.2 mlS maS lkS levelS strategyS lastFlushS bsS ssS insS q2 q4 q7 r5l r6l r3l q1 q5 q13).2.2 hl3
    subst hins0
    obtain ⟨wm, hm, pb, hb, pblk, hblk, W, I, m1, m2, blkP, blkH, hwm, hhm, hpv, hhd, hpb, hhb, hW, hbm, hrd1, hold,
      hI, hpb2, hbwP, hmmP, hrdP, hothP, hhb3, hbwH, hmmH, hrdH, hothH⟩ := hpost
    have epb : pb = dw.prevBid := by
      have := Option.some.inj (hpv.symm.trans r6'); injection this
    have ehb : hb = dw.headBid := by
      have := Option.some.inj (hhd.symm.trans f6'); injection this
    subst epb ehb
    have ehblk : hblkS = hblk := Option.some.inj (hmbS.symm.trans hhb)
    subst hblkS
    have ewm : wmask = wm := Option.some.inj (rwm.symm.trans hwm)
    have ehm : hmS = hm := Option.some.inj (f4.symm.trans hhm)
    subst ewm ehm
    have hpbR0 := hpbR
    obtain ⟨pblkR, hpbR', hpkR, _, hpszR, _⟩ := hpbR
    rw [hpb, Option.some.injEq] at hpbR'; subst hpbR'
    have hfr : FastInsFrame m m3 dw := by
      refine ⟨fun b h1 h2 h3 => (hmmH.2.1 b h2).trans ((hmmP.2.1 b h3).trans (hbm.otherEq b h1)), fun s0' hs0' => ?_⟩
      obtain ⟨s1, hs1, hme, hby⟩ := hbm.blkRel s0' hs0'
      exact ⟨s1, (hmmH.2.1 _ hne_sh).trans ((hmmP.2.1 _ hne_sp).trans hs1), hme, fun i hi => hby i hi⟩
    have hpv32 : m3.blocks dw.prevBid = m2.blocks dw.prevBid := hmmH.2.1 _ hne_ph
    have hhd21 : m2.blocks dw.headBid = m1.blocks dw.headBid := hmmP.2.1 _ (Ne.symm hne_ph)
    have hhd10 : m1.blocks dw.headBid = m.blocks dw.headBid := hbm.otherEq _ (Ne.symm hne_sh)
    have hpv10 : m1.blocks dw.prevBid = m.blocks dw.prevBid := hbm.otherEq _ (Ne.symm hne_sp)
    have hImod : I = ssS % wsize := by
      rw [hI, wb4, wb3]
      first | exact Nat.and_two_pow_sub_one_eq_mod _ _ | exact Nat.and_pow_two_sub_one_eq_mod _ _
    have hW32 : W.toNat < 2 ^ 32 := W.isLt
    have hih3 : readNatField? prog.tags m3 (.ptr dw.stBid 0) "internal_state" "ins_h" = some W.toNat := by
      refine readNatField?_of_readVal_u32_bl hok (fld := "ins_h") (fd := ⟨"ins_h", 128, .typedef "uInt" (.int .u32), 4, 4⟩)
        rfl rfl ?_ hW32
      rw [readVal_eq_of_blocks_eq prog.tags ((hmmH.2.1 _ hne_sh).trans (hmmP.2.1 _ hne_sp)), hrd1,
        BitVec.ofNat_toNat, BitVec.setWidth_eq]
    have hWlt : W.toNat < hsS := by omega
    have hg0 := dbD4_hg_of_inv hinv hlvl (by omega) hmt hhs hws hss hins
    exact dbS2_vpc_insert0 hWlt (by omega) hss16 hold hrdH
      (fun i hi hne => by rw [hothH i hne (by omega), readVal_eq_of_blocks_eq prog.tags (hhd21.trans hhd10)])
      (by rw [readVal_eq_of_blocks_eq prog.tags hpv32, ← hImod]; exact hrdP)
      (fun j hj hjne => by
        rw [readVal_eq_of_blocks_eq prog.tags hpv32, hothP j (by rw [hImod]; exact hjne) (by omega),
          readVal_eq_of_blocks_eq prog.tags hpv10])
      hg0.1 (fun i hi => by obtain ⟨hv, h1, h2, _⟩ := hg0.2 i hi; exact ⟨hv, h1, h2⟩)

end Zlib.Proof

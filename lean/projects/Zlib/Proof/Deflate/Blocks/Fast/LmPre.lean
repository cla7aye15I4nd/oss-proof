import Zlib.Proof.Deflate.Blocks.Fast.LmCall
import Zlib.Proof.Deflate.Blocks.Fast.LitIns

/-!
# `deflate_fast`: `LongestMatchPre2` right after `INSERT_STRING` (`Zlib.Proof.DeflateBlocksFastLmPre`)

Proves P1's `dbP1_LmPreObl`. The insertion at `p = strstart` with `insert = 0` keeps the hash chain
`ValidPrevChain … strstart` (the new head entry equals the bound; `prev[p % w_size] = old head < p`),
so `DeflateMatchInv` (which, unlike `DeflateStateInv`, has no strict-head clause) holds at the
post-insert memory, and the candidate `cur_match = old head` is `PrevReachable` via the new entry.
-/

namespace Zlib.Proof

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate
open Zlib.Proof.TreesCore Zlib.Proof.TreesBuild

set_option maxRecDepth 200000
set_option maxHeartbeats 1600000

private theorem dbQ2_pr_pos {tags : TypeEnv} {m : Mem}
    {headBid prevBid : BlockId} {hsize wsize bound p : Nat}
    (h : PrevReachable tags m headBid prevBid hsize wsize bound p) : 0 < p ∧ bound < p + wsize := by
  induction h with
  | head _ hp0 _ hhor _ => exact ⟨hp0, hhor⟩
  | step _ hp0 _ hhor _ _ => exact ⟨hp0, hhor⟩

private theorem dbQ2_pr_lt {tags : TypeEnv} {m : Mem}
    {headBid prevBid : BlockId} {hsize wsize strstart p : Nat}
    (hvpc : ValidPrevChain tags m headBid prevBid hsize wsize strstart)
    (hhd : ∀ i < hsize, ∃ hv : BitVec 16,
      Sem.readVal tags m headBid (Int64.ofNat (2 * i)) (.int .u16) = some (.int .u16 hv) ∧
      (hv.toNat = 0 ∨ hv.toNat + 0 < strstart))
    (hpr : PrevReachable tags m headBid prevBid hsize wsize strstart p) :
    p < strstart := by
  induction hpr with
  | @head i hv hi hp0 _ _ hrv =>
    obtain ⟨hv0, hrv0, hlt0⟩ := hhd i hi
    rw [hrv] at hrv0; injection hrv0 with heq; injection heq with _ hbveq; subst hbveq
    omega
  | step hq _ _ _ hrv ih =>
    obtain ⟨pv0, hrv0, hlt0⟩ := hvpc.2 _ hq
    rw [hrv] at hrv0; injection hrv0 with heq; injection heq with _ hbveq; subst hbveq
    omega

private theorem dbQ2_mod_ne {p str wsize : Nat}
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

/-- Inserting the current position `strstart` (insert = 0) keeps the chain at bound `strstart`. -/
theorem dbQ2_vpc_insert_at {tags : TypeEnv} {m m' : Mem}
    {headBid prevBid : BlockId} {hsize wsize strstart insH : Nat} {oldHv : BitVec 16}
    (hinsH : insH < hsize) (hwpos : 0 < wsize) (hss16 : strstart < 65536)
    (hold_rd : Sem.readVal tags m headBid (Int64.ofNat (2 * insH)) (.int .u16) = some (.int .u16 oldHv))
    (hnew_hd : Sem.readVal tags m' headBid (Int64.ofNat (2 * insH)) (.int .u16) =
      some (.int .u16 (BitVec.ofNat 16 strstart)))
    (hoth_hd : ∀ i < hsize, i ≠ insH →
      Sem.readVal tags m' headBid (Int64.ofNat (2 * i)) (.int .u16) =
        Sem.readVal tags m headBid (Int64.ofNat (2 * i)) (.int .u16))
    (hnew_pv : Sem.readVal tags m' prevBid (Int64.ofNat (2 * (strstart % wsize))) (.int .u16) =
      some (.int .u16 oldHv))
    (hoth_pv : ∀ j < wsize, j ≠ strstart % wsize →
      Sem.readVal tags m' prevBid (Int64.ofNat (2 * j)) (.int .u16) =
        Sem.readVal tags m prevBid (Int64.ofNat (2 * j)) (.int .u16))
    (hvpc : ValidPrevChain tags m headBid prevBid hsize wsize strstart)
    (hhd : ∀ i < hsize, ∃ hv : BitVec 16,
      Sem.readVal tags m headBid (Int64.ofNat (2 * i)) (.int .u16) = some (.int .u16 hv) ∧
      (hv.toNat = 0 ∨ hv.toNat + 0 < strstart)) :
    ValidPrevChain tags m' headBid prevBid hsize wsize strstart := by
  have hstr_nat : (BitVec.ofNat 16 strstart).toNat = strstart := by
    simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hss16]
  have hold_bound : oldHv.toNat = 0 ∨ oldHv.toNat + 0 < strstart := by
    obtain ⟨hv0, hrv0, hb0⟩ := hhd insH hinsH
    rw [hold_rd] at hrv0; injection hrv0 with h1; injection h1 with _ h2; subst h2; exact hb0
  have hreach_inv : ∀ p, PrevReachable tags m' headBid prevBid hsize wsize strstart p →
      PrevReachable tags m headBid prevBid hsize wsize strstart p ∨ p = strstart := by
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
      · have hq_lt : q < strstart := dbQ2_pr_lt hvpc hhd hq_old
        have hq_hor : strstart < q + wsize := (dbQ2_pr_pos hq_old).2
        have hmod_ne : q % wsize ≠ strstart % wsize := dbQ2_mod_ne hq_lt (by omega)
        rw [hoth_pv (q % wsize) (Nat.mod_lt q hwpos) hmod_ne] at hrv
        exact Or.inl (.step hq_old hp0 hle hhor hrv)
      · rw [hnew_pv] at hrv
        injection hrv with h1; injection h1 with _ h2; subst h2
        exact Or.inl (.head hinsH hp0 hle hhor hold_rd)
  refine ⟨fun i hi => ?_, fun p hpr => ?_⟩
  · by_cases heq : i = insH
    · subst heq; exact ⟨_, hnew_hd, by omega⟩
    · obtain ⟨hv, hrv, hb⟩ := hhd i hi
      exact ⟨hv, (hoth_hd i hi heq).trans hrv, by omega⟩
  · rcases hreach_inv p hpr with hp_old | rfl
    · have hp_lt : p < strstart := dbQ2_pr_lt hvpc hhd hp_old
      have hp_hor : strstart < p + wsize := (dbQ2_pr_pos hp_old).2
      have hmod_ne : p % wsize ≠ strstart % wsize := dbQ2_mod_ne hp_lt (by omega)
      obtain ⟨pv, hrv, hlt⟩ := hvpc.2 p hp_old
      exact ⟨pv, (hoth_pv (p % wsize) (Nat.mod_lt p hwpos) hmod_ne).trans hrv, hlt⟩
    · rcases hold_bound with h0 | h0
      · -- `oldHv = 0`: the chain continues to 0, which is never reachable
        exact ⟨oldHv, hnew_pv, by have := (dbQ2_pr_pos hpr).1; omega⟩
      · exact ⟨oldHv, hnew_pv, by omega⟩

/-- Insertion of `strstart` (insert = 0), nothing else changed except `ins_h`: `DeflateStateInvCore`. -/
theorem dbB1_coreIns0 {tags : TypeEnv} {gEnv : Env} {m1 m2 : Mem} {sb : BlockId} {soff : Int64}
    {dw : DeflateWitness} {ss : Nat} {lvl : Int}
    (hc : DeflateStateInvCore tags gEnv m1 (.ptr sb soff) dw)
    (hstr : DeflateStrictHeadExtra tags m1 dw)
    (hsb : m2.blocks sb = m1.blocks sb)
    (hwin : m2.blocks dw.winBid = m1.blocks dw.winBid)
    (hpbE : m2.blocks dw.pbufBid = m1.blocks dw.pbufBid)
    (hprvB : ∀ pblk, m1.blocks dw.prevBid = some pblk → ∃ pblk', m2.blocks dw.prevBid = some pblk' ∧
      BlockMetaEq pblk pblk')
    (hhdB : ∀ hblk, m1.blocks dw.headBid = some hblk → ∃ hblk', m2.blocks dw.headBid = some hblk' ∧
      BlockMetaEq hblk hblk')
    (hpnp2 : ∀ ws, readNatField? tags m1 (.ptr dw.stBid 0) "internal_state" "w_size" = some ws →
      NonPtrBytes m2 dw.prevBid (2 * ws))
    (hst2 : HeapRwBlock m2 dw.stBid 5968 8)
    (hrf : ∀ fld, fld ≠ "ins_h" →
      readField? tags m2 (.ptr dw.stBid 0) "internal_state" fld =
        readField? tags m1 (.ptr dw.stBid 0) "internal_state" fld)
    (hrvS : ∀ (off : Nat) (ty : CTy), off < 2 ^ 63 → (∀ j < sizeofTy tags ty, ¬ (128 ≤ off + j ∧ off + j < 132)) →
      Sem.readVal tags m2 dw.stBid (Int64.ofNat off) ty = Sem.readVal tags m1 dw.stBid (Int64.ofNat off) ty)
    (hss1 : readNatField? tags m1 (.ptr dw.stBid 0) "internal_state" "strstart" = some ss)
    {look : Nat} (hlk : readNatField? tags m1 (.ptr dw.stBid 0) "internal_state" "lookahead" = some look)
    (hlk1 : 1 ≤ look)
    (hlvl : readIntField? tags m1 (.ptr dw.stBid 0) "internal_state" "level" = some lvl) (hlvl0 : lvl ≠ 0)
    {hix ih' : Nat} {oldHv : BitVec 16}
    (hins0 : readNatField? tags m1 (.ptr dw.stBid 0) "internal_state" "insert" = some 0)
    (hhs : ∀ hs, readNatField? tags m1 (.ptr dw.stBid 0) "internal_state" "hash_size" = some hs → hix < hs ∧ ih' < hs)
    (hih2 : readNatField? tags m2 (.ptr dw.stBid 0) "internal_state" "ins_h" = some ih')
    (hold_rd : Sem.readVal tags m1 dw.headBid (Int64.ofNat (2 * hix)) (.int .u16) = some (.int .u16 oldHv))
    (hnew_hd : Sem.readVal tags m2 dw.headBid (Int64.ofNat (2 * hix)) (.int .u16) =
      some (.int .u16 (BitVec.ofNat 16 ss)))
    {HB : Nat} (hHB : ∀ hs, readNatField? tags m1 (.ptr dw.stBid 0) "internal_state" "hash_size" = some hs → 2 * hs ≤ HB)
    (hoth_hd : ∀ i, i ≠ hix → 2 * i + 2 ≤ HB → Sem.readVal tags m2 dw.headBid (Int64.ofNat (2 * i)) (.int .u16) =
      Sem.readVal tags m1 dw.headBid (Int64.ofNat (2 * i)) (.int .u16))
    (hpv : ∀ ws, readNatField? tags m1 (.ptr dw.stBid 0) "internal_state" "w_size" = some ws →
      Sem.readVal tags m2 dw.prevBid (Int64.ofNat (2 * (ss % ws))) (.int .u16) = some (.int .u16 oldHv) ∧
      ∀ j < ws, j ≠ ss % ws → Sem.readVal tags m2 dw.prevBid (Int64.ofNat (2 * j)) (.int .u16) =
        Sem.readVal tags m1 dw.prevBid (Int64.ofNat (2 * j)) (.int .u16)) :
    DeflateStateInvCore tags gEnv m2 (.ptr sb soff) dw := by
  have hssb : ∀ ws, readNatField? tags m1 (.ptr dw.stBid 0) "internal_state" "w_size" = some ws →
      ss < 2 * ws ∧ ss < 65536 ∧ 0 < ws := by
    intro ws hws
    obtain ⟨wbX, wsX, _, wzX, _, r2X, _, _, _, w6, w7, _, w9, _, _, _, _, _, _, _, _, _, _, _, ssX, _, lkX,
      _, _, _, _, _, _, _, _, _, _, _, _, _, q5', _, q7', _, _, _, _, _, _, _, _, _, e2', _⟩ :=
      hc.2.2.2.2.2.2.2.2.2.2.2.2.1
    have e := Option.some.inj (r2X.symm.trans hws); subst e
    have e5' : ssX = ss := Option.some.inj (q5'.symm.trans hss1)
    have e7' : lkX = look := Option.some.inj (q7'.symm.trans hlk)
    have hpw : 2 ^ wbX ≤ 2 ^ 15 := Nat.pow_le_pow_right (by decide) w6
    have hp0 : 0 < 2 ^ wbX := Nat.two_pow_pos _
    omega
  have hn : ∀ fld, fld ≠ "ins_h" →
      readNatField? tags m2 (.ptr dw.stBid 0) "internal_state" fld =
        readNatField? tags m1 (.ptr dw.stBid 0) "internal_state" fld :=
    fun fld hf => by unfold readNatField?; rw [hrf fld hf]
  have hi : ∀ fld, fld ≠ "ins_h" →
      readIntField? tags m2 (.ptr dw.stBid 0) "internal_state" fld =
        readIntField? tags m1 (.ptr dw.stBid 0) "internal_state" fld :=
    fun fld hf => by unfold readIntField?; rw [hrf fld hf]
  have hzs : ∀ fld, readField? tags m2 (.ptr sb soff) "z_stream_s" fld =
      readField? tags m1 (.ptr sb soff) "z_stream_s" fld := fun _ => readField?_congr_block tags hsb
  have hR : ∀ off ty, 132 ≤ off → off < 2 ^ 63 →
      Sem.readVal tags m2 dw.stBid (Int64.ofNat off) ty = Sem.readVal tags m1 dw.stBid (Int64.ofNat off) ty :=
    fun off ty h1 h2 => hrvS off ty h2 (fun j _ hP => by omega)
  rcases hc with ⟨hnd, _hhst, hs1, hs2, hs3, hop, had, hstrm_f, hstat, hwrap, hgz0, hsc,
    hw, hpbuf, hdesc, htr, hlt, hdt, hblt, hblc, hdep, hchain, hsym⟩
  refine ⟨hnd, hst2, (hzs _).trans hs1, (hzs _).trans hs2, (hzs _).trans hs3,
    by rw [hzs]; exact hop, by unfold readNatField? at had ⊢; rw [hzs]; exact had,
    (hrf "strm" (by decide)).trans hstrm_f,
    by rw [hi "status" (by decide)]; exact hstat,
    by rw [hi "wrap" (by decide), hi "status" (by decide)]; exact hwrap,
    by rw [hrf "gzhead" (by decide)]; exact hgz0,
    ?_, ?_, ?_, ?_, ?_,
    fun i hi' => by rw [hR _ _ (by omega) (by omega), hR _ _ (by omega) (by omega)]; exact hlt i hi',
    fun i hi' => by rw [hR _ _ (by omega) (by omega), hR _ _ (by omega) (by omega)]; exact hdt i hi',
    fun i hi' => by rw [hR _ _ (by omega) (by omega), hR _ _ (by omega) (by omega)]; exact hblt i hi',
    fun i hi' => by rw [hR _ _ (by omega) (by omega)]; exact hblc i hi',
    fun i hi' => by rw [hR _ _ (by omega) (by omega)]; exact hdep i hi',
    ?_, ?_⟩
  · rcases hsc with ⟨a1, a2, a3, a4, a5, r1, r2, e1, r3, r4, l1, l2, r5, l3, l4⟩
    exact ⟨a1, a2, a3, a4, a5, (hn "gzindex" (by decide)).trans r1, (hn "method" (by decide)).trans r2, e1,
      (hi "last_flush" (by decide)).trans r3, (hi "level" (by decide)).trans r4, l1, l2,
      (hi "strategy" (by decide)).trans r5, l3, l4⟩
  · rcases hw with ⟨wb, ws, wm, wz, r1, r2, r3, r4, b1, b2, b3, b4, b5,
      r5, hwh, r6, hpb, hpba, hpnp, hhash, hpos⟩
    refine ⟨wb, ws, wm, wz,
      (hn "w_bits" (by decide)).trans r1, (hn "w_size" (by decide)).trans r2,
      (hn "w_mask" (by decide)).trans r3, (hn "window_size" (by decide)).trans r4,
      b1, b2, b3, b4, b5, (hrf "window" (by decide)).trans r5, hwh.congr_blocks hwin,
      (hrf "prev" (by decide)).trans r6, ?_, ?_, hpnp2 ws r2, ?_, ?_⟩
    · obtain ⟨pb, hpb1, hpk, hpp, hpsz, hpal⟩ := hpb
      obtain ⟨pb', hpb2', hme⟩ := hprvB pb hpb1
      exact ⟨pb', hpb2', hme.2.2.2.1.trans hpk, hme.2.2.1.trans hpp, by rw [hme.1]; exact hpsz,
        by rw [hme.2.1]; exact hpal⟩
    · intro pb' hpb'
      obtain ⟨pb, hpb1, _⟩ := hpb
      obtain ⟨pb2, hpb2', hme⟩ := hprvB pb hpb1
      rw [hpb2', Option.some.injEq] at hpb'; subst hpb'
      rw [hme.2.2.2.2]; exact hpba pb hpb1
    · rcases hhash with ⟨ih, hb, hs, hm, hsh, hblk, f1, f2, f3, f4, f5, g1, g2, g3, g4, g5, g6, g7,
        f6, hmb, k1, k2, k3, k4, k5, hrd⟩
      obtain ⟨hblk', hmb', hme⟩ := hhdB hblk hmb
      obtain ⟨hlt1, hlt2⟩ := hhs hs f3
      obtain ⟨hss2w, hss16, _⟩ := hssb ws r2
      refine ⟨ih', hb, hs, hm, hsh, hblk', hih2, (hn "hash_bits" (by decide)).trans f2,
        (hn "hash_size" (by decide)).trans f3, (hn "hash_mask" (by decide)).trans f4,
        (hn "hash_shift" (by decide)).trans f5,
        g1, g2, g3, g4, g5, g6, hlt2,
        (hrf "head" (by decide)).trans f6, hmb', hme.2.2.2.1.trans k1, hme.2.2.1.trans k2,
        by rw [hme.1]; exact k3, by rw [hme.2.1]; exact k4, by rw [hme.2.2.2.2]; exact k5, fun i hi' => ?_⟩
      by_cases hih : i = hix
      · subst hih
        refine ⟨BitVec.ofNat 16 ss, hnew_hd, ?_⟩
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hss16]; exact hss2w
      · obtain ⟨hv, hrv, hlt⟩ := hrd i hi'
        exact ⟨hv, by rw [hoth_hd i hih (by have := hHB _ f3; omega)]; exact hrv, hlt⟩
    · rcases hpos with ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14, p15, wblk1,
        q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15,
        c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, hmwb1, hbytes1⟩
      exact ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14, p15, wblk1,
        (hi "block_start" (by decide)).trans q1, (hn "match_length" (by decide)).trans q2,
        (hn "prev_match" (by decide)).trans q3, (hi "match_available" (by decide)).trans q4,
        (hn "strstart" (by decide)).trans q5, (hn "match_start" (by decide)).trans q6,
        (hn "lookahead" (by decide)).trans q7, (hn "prev_length" (by decide)).trans q8,
        (hn "max_chain_length" (by decide)).trans q9, (hn "max_lazy_match" (by decide)).trans q10,
        (hn "good_match" (by decide)).trans q11, (hi "nice_match" (by decide)).trans q12,
        (hn "insert" (by decide)).trans q13, (hi "slid" (by decide)).trans q14,
        (hn "high_water" (by decide)).trans q15,
        c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, hwin ▸ hmwb1, hbytes1⟩
  · rcases hpbuf with ⟨lb, pbs, poo, pend, sn0, se0, ol, sl, mt, bb, bv, bu, pblk,
      r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14,
      k1, k2, k3, k4, k5, k6, k7, k8, k9, k10, k11, k12, hmpb, pb2, pb3, pb4, pb5, pb6, pb7⟩
    exact ⟨lb, pbs, poo, pend, sn0, se0, ol, sl, mt, bb, bv, bu, pblk,
      (hn "lit_bufsize" (by decide)).trans r1, (hn "pending_buf_size" (by decide)).trans r2,
      (hrf "pending_buf" (by decide)).trans r3, (hrf "pending_out" (by decide)).trans r4,
      (hn "pending" (by decide)).trans r5, (hrf "sym_buf" (by decide)).trans r6,
      (hn "sym_next" (by decide)).trans r7, (hn "sym_end" (by decide)).trans r8,
      (hn "opt_len" (by decide)).trans r9, (hn "static_len" (by decide)).trans r10,
      (hn "matches" (by decide)).trans r11, (hn "bi_buf" (by decide)).trans r12,
      (hi "bi_valid" (by decide)).trans r13, (hi "bi_used" (by decide)).trans r14,
      k1, k2, k3, k4, k5, k6, k7, k8, k9, k10, k11, k12, hpbE ▸ hmpb, pb2, pb3, pb4, pb5, pb6, pb7⟩
  · rcases hdesc with ⟨b1, b2, b3, g1, g2, g3, d1, d2, d3, d4, d5, d6⟩
    exact ⟨b1, b2, b3, g1, g2, g3,
      (hR 2904 _ (by omega) (by omega)).trans d1, (hR 2920 _ (by omega) (by omega)).trans d2,
      (hR 2928 _ (by omega) (by omega)).trans d3, (hR 2944 _ (by omega) (by omega)).trans d4,
      (hR 2952 _ (by omega) (by omega)).trans d5, (hR 2968 _ (by omega) (by omega)).trans d6⟩
  · rcases htr with ⟨a1, a2, a3, a4, a5, v1, v2, v3, r1, r2, k1, k2, k3, k4⟩
    exact ⟨a1, a2, a3, a4, a5,
      (hR 2912 _ (by omega) (by omega)).trans v1, (hR 2936 _ (by omega) (by omega)).trans v2,
      (hR 2960 _ (by omega) (by omega)).trans v3,
      (hi "heap_len" (by decide)).trans r1, (hi "heap_max" (by decide)).trans r2, k1, k2, k3, k4⟩
  · intro lv mt ws hs ss' ins f1 f2 f4 f5 f6 f7
    rw [hi "level" (by decide)] at f1; rw [hn "matches" (by decide)] at f2
    rw [hn "w_size" (by decide)] at f4; rw [hn "hash_size" (by decide)] at f5
    rw [hn "strstart" (by decide)] at f6; rw [hn "insert" (by decide)] at f7
    have e6 := Option.some.inj (hss1.symm.trans f6); subst e6
    have elv := Option.some.inj (hlvl.symm.trans f1); subst elv
    obtain ⟨c2, _⟩ := hchain lvl mt ws hs ss ins f1 f2 f4 f5 hss1 f7
    obtain ⟨hh1, _⟩ := hstr.1 lvl mt hs ws ss ins f1 f2 f5 f4 hss1 f7
    have ei := Option.some.inj (hins0.symm.trans f7); subst ei
    refine ⟨fun ho => ?_, fun ha => absurd ha.1 hlvl0⟩
    obtain ⟨_, hss16, hwpos⟩ := hssb ws f4
    obtain ⟨hlt1, _⟩ := hhs hs f5
    obtain ⟨hnew_pv, hoth_pv⟩ := hpv ws f4
    exact dbQ2_vpc_insert_at hlt1 hwpos hss16 hold_rd hnew_hd
      (fun i hi0 hne => hoth_hd i hne (by have := hHB _ f5; omega)) hnew_pv hoth_pv (c2 ho)
      (fun i hi' => hh1 ho i hi')
  · rcases hsym with ⟨lb, sn, ol, sl, pblk, r1, r2, r3, r4, hpb1, e1, e2, e3, hd, hl, hdd, hbl⟩
    exact ⟨lb, sn, ol, sl, pblk, (hn "lit_bufsize" (by decide)).trans r1, (hn "sym_next" (by decide)).trans r2,
      (hn "opt_len" (by decide)).trans r3, (hn "static_len" (by decide)).trans r4, hpbE ▸ hpb1, e1, e2, e3, hd,
      fun i hi' => by rw [hR _ _ (by omega) (by omega)]; exact hl i hi',
      fun i hi' => by rw [hR _ _ (by omega) (by omega)]; exact hdd i hi',
      fun i hi' => by rw [hR _ _ (by omega) (by omega)]; exact hbl i hi'⟩

theorem dbB1_baseRest {tags : TypeEnv} {m1 m2 : Mem} {dw : DeflateWitness}
    (hrf : ∀ fld, fld ≠ "ins_h" →
      readField? tags m2 (.ptr dw.stBid 0) "internal_state" fld =
        readField? tags m1 (.ptr dw.stBid 0) "internal_state" fld)
    (h : DeflateBaseRestExtra tags m1 dw) : DeflateBaseRestExtra tags m2 dw := by
  have hn : ∀ fld, fld ≠ "ins_h" →
      readNatField? tags m2 (.ptr dw.stBid 0) "internal_state" fld =
        readNatField? tags m1 (.ptr dw.stBid 0) "internal_state" fld :=
    fun fld hf => by unfold readNatField?; rw [hrf fld hf]
  have hi : ∀ fld, fld ≠ "ins_h" →
      readIntField? tags m2 (.ptr dw.stBid 0) "internal_state" fld =
        readIntField? tags m1 (.ptr dw.stBid 0) "internal_state" fld :=
    fun fld hf => by unfold readIntField?; rw [hrf fld hf]
  rcases h with ⟨hbi, hgz, hmatch⟩
  refine ⟨?_, ?_, ?_⟩
  · intro st bv h1 h2; rw [hi "status" (by decide)] at h1; rw [hi "bi_valid" (by decide)] at h2; exact hbi st bv h1 h2
  · intro hgn st h1; rw [hrf "gzhead" (by decide)] at hgn; rw [hi "status" (by decide)] at h1; exact hgz hgn st h1
  · intro ml ma lk lv sg lf bs ss ins f1 f2 f3 f4 f5 f6 f7 f8 f9
    rw [hn "match_length" (by decide)] at f1; rw [hi "match_available" (by decide)] at f2
    rw [hn "lookahead" (by decide)] at f3; rw [hi "level" (by decide)] at f4
    rw [hi "strategy" (by decide)] at f5; rw [hi "last_flush" (by decide)] at f6
    rw [hi "block_start" (by decide)] at f7; rw [hn "strstart" (by decide)] at f8
    rw [hn "insert" (by decide)] at f9
    exact hmatch ml ma lk lv sg lf bs ss ins f1 f2 f3 f4 f5 f6 f7 f8 f9

theorem dbB1_idle {tags : TypeEnv} {m1 m2 : Mem} {dw : DeflateWitness}
    (hrf : ∀ fld, fld ≠ "ins_h" →
      readField? tags m2 (.ptr dw.stBid 0) "internal_state" fld =
        readField? tags m1 (.ptr dw.stBid 0) "internal_state" fld)
    (h : DeflateIdleLookExtra tags m1 dw) : DeflateIdleLookExtra tags m2 dw := by
  have hn : ∀ fld, fld ≠ "ins_h" →
      readNatField? tags m2 (.ptr dw.stBid 0) "internal_state" fld =
        readNatField? tags m1 (.ptr dw.stBid 0) "internal_state" fld :=
    fun fld hf => by unfold readNatField?; rw [hrf fld hf]
  have hi : ∀ fld, fld ≠ "ins_h" →
      readIntField? tags m2 (.ptr dw.stBid 0) "internal_state" fld =
        readIntField? tags m1 (.ptr dw.stBid 0) "internal_state" fld :=
    fun fld hf => by unfold readIntField?; rw [hrf fld hf]
  intro lk lv lf bs ss f1 f2 f3 f4 f5
  rw [hn "lookahead" (by decide)] at f1; rw [hi "level" (by decide)] at f2
  rw [hi "last_flush" (by decide)] at f3; rw [hi "block_start" (by decide)] at f4
  rw [hn "strstart" (by decide)] at f5
  exact h lk lv lf bs ss f1 f2 f3 f4 f5

theorem dbB1_mmr_blkMut {m m' : Mem} {b : BlockId} {lo hi : Nat} (h : MemMutRange m m' b lo hi) :
    BlkMut m m' b (fun i => lo ≤ i ∧ i < hi) :=
  ⟨h.1, h.2.1, fun s0 hs0 => let ⟨s1, h1, h2, h3⟩ := h.2.2 s0 hs0
    ⟨s1, h1, h2, fun i hi' => h3 i (by omega)⟩⟩

theorem dbB1_sub32 {a b : Nat} (ha : a < 2 ^ 32) (hb : b ≤ a) :
    (BitVec.ofNat 32 a - BitVec.ofNat 32 b).toNat = a - b := by
  have hb2 : b < 2 ^ 32 := by omega
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb2,
    show 2 ^ 32 - b + a = (a - b) + 2 ^ 32 by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

/-- `LongestMatchPre2` right after `INSERT_STRING` (P1's narrowed `dbP1_LmPreObl`). -/
theorem dbB1_lmPre_holds {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) : dbP1_LmPreObl prog gEnv m0 os0 := by
  intro s0 n r m os stBid flush lookC ssC oldHv m3 ws hctx hz hws hguard
  obtain ⟨hl1, hl2, _, _, hmid, hhh, hlkC, h3, hssC, hpost⟩ := hctx
  have hok := internalStateLayoutOK_of_init h
  have hcs := internalStateSchemaComplete_of_init h
  obtain ⟨hos, hs0, hregs, ⟨vbf, hbf⟩, stBid', flush', hl1', hl2', hpre, hcomp, ⟨look, hlk, hlk1⟩, hmeas, hhw, htyM, -⟩ := id hmid
  rw [hl1] at hl1'; rw [hl2] at hl2'
  simp only [Option.some.injEq, Prod.mk.injEq, Val.ptr.injEq, Val.int.injEq, heq_eq_eq, true_and,
    and_true] at hl1' hl2'
  subst hl1' hl2'
  dsimp only at hos hs0 hregs hbf hpre hcomp hlk hmeas
  have hs_r : r.lookup "s" = some (.ptr stBid 0, huffSPtrTy) := (hregs "s" (by decide)).trans hl1
  have hs_r0 := hs_r
  have hpre' := hpre
  rcases hpre' with ⟨⟨⟨hlibm, sPtr, flp, strmPtr, sb, soff, dw, nI, nO, aI, aO, hargs, hsp, hstrmp, _, _,
      _, hinv, _, _, _, _, _, hpend, hsb, _, _, _, _, r_ai, _, _, _, _, _, _⟩, sP2, fl2, lvl, hargs2, hlvl, hlvl0, hma⟩,
      stB3, fl3, hargs3, hx⟩
  subst hsp hstrmp
  have hst : stBid = dw.stBid := by
    simp only [List.cons.injEq, Val.ptr.injEq, and_true] at hargs; exact hargs.1
  subst hst
  have e3 := (List.cons.inj hargs3).1
  injection e3 with e3a _
  subst e3a
  obtain ⟨rfl, -⟩ := List.cons.inj hargs2
  -- reads at `m`
  rcases hinv.1.2.2.2.2.2.2.2.2.2.2.2.2.1 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      bsS, mlS, _, maS, ssS, _, lkS, _, _, _, _, _, insS, _, _, _, q1, q2, _, q4, q5, _, q7, _, _, _, _, _, q13, _⟩
  have e7 : lkS = look := Option.some.inj (q7.symm.trans hlk)
  subst lkS
  rcases hinv.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1 with ⟨lbS, _, _, _, snS, seS, _, _, _, _, _, _, pblkS,
      rlb, _, _, _, _, _, r7, r8, _, _, _, _, _, _, k1, _, _, k4, k5, _, _, _, _, _, _, _,
      pb1, _, _, _, _, _, pb7⟩
  obtain ⟨sblk0, hsb0, hk0, hrw0, hsz0, hal0⟩ := hinv.1.2.1
  have hba0 : sblk0.baseAddr.toNat % 8 = 0 :=
    baseAddr_mod8_of_typedCell_internalState h hsb0 (DeflateStateInvCore.to_structAt_empty h hinv.1).toTypedCell
  have hroom : snS + 3 ≤ seS := hx.2.1 snS seS r7 r8
  have hnd := hinv.1.1
  simp only [DeflateWitness.ownedList, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
    not_or] at hnd
  have hsb' := hsb
  simp only [DeflateWitness.ownedList, List.mem_cons, List.not_mem_nil, or_false, not_or] at hsb'
  have ess : ssS = ssC := Option.some.inj (q5.symm.trans hssC)
  subst ess
  have h3' : 3 ≤ look := by have := Option.some.inj (hlkC.symm.trans hlk); omega
  rcases hinv.1.2.2.2.2.2.2.2.2.2.2.2.1 with ⟨_, _, lastFlushS, levelS, strategyS, _, _, _, r3l, r5l, _, _, r6l, _, _⟩
  have hins0 : readNatField? prog.tags m (.ptr dw.stBid 0) "internal_state" "insert" = some 0 := by
    have := (hinv.2.1.2.2 mlS maS look levelS strategyS lastFlushS bsS ssS insS q2 q4 q7 r5l r6l r3l q1 q5 q13).2.2 h3'
    rw [← this]; exact q13
  -- the insertion frame `m → m3`
  obtain ⟨wm, hm, pb, hb, pblk, hblk, W, I, m1, m2, blkP, blkH, hwm, hhm, hpv, hhd, hpb, hhb, hW, hbm, hrd1, hold, hI,
    hpb2, hbwP, hmmP, hrdP, hothP, hhb3, hbwH, hmmH, hrdH, hothH⟩ := hpost
  rcases hinv.1.2.2.2.2.2.2.2.2.2.2.2.2.1 with ⟨wbits, wsize, wmask, winSize, _, rws, rwm, _, _, wb2, wb3, wb4, _,
    _, _, r6', hpbR, _, hpnp, hhash, _⟩
  have hpbR0 := hpbR
  obtain ⟨ihS, hbits, hsS, hmS, hshS, hblkS, f1, f2, f3, f4, f5, g1, g2, g3, g4, g5, g6, g7, f6', hmbS, k1, k2, k3,
    k4, k5, _⟩ := hhash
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
  obtain ⟨pblkR, hpbR', _, _, hpszR, _⟩ := hpbR
  rw [hpb, Option.some.injEq] at hpbR'; subst hpbR'
  have hpw2 : 0 < 2 ^ hbits := Nat.two_pow_pos _
  have hpw1 : 0 < 2 ^ wbits := Nat.two_pow_pos _
  have hpwb : 2 ^ wbits ≤ 2 ^ 15 := Nat.pow_le_pow_right (by decide) wb2
  have hne_sp : dw.stBid ≠ dw.prevBid := hnd.1.2.1
  have hne_sh : dw.stBid ≠ dw.headBid := hnd.1.2.2.1
  have hne_ph : dw.prevBid ≠ dw.headBid := hnd.2.2.1.1
  have hfr : FastInsFrame m m3 dw := by
    refine ⟨fun b h1 h2 h3 => (hmmH.2.1 b h2).trans ((hmmP.2.1 b h3).trans (hbm.otherEq b h1)), fun s0' hs0' => ?_⟩
    obtain ⟨s1, hs1, hme, hby⟩ := hbm.blkRel s0' hs0'
    exact ⟨s1, (hmmH.2.1 _ hne_sh).trans ((hmmP.2.1 _ hne_sp).trans hs1), hme, fun i hi => hby i hi⟩
  obtain ⟨sA, hsA, hmA, _⟩ := hfr.2 sblk0 hsb0
  have hrfA : ∀ fld, fld ≠ "ins_h" →
      readField? prog.tags m3 (.ptr dw.stBid 0) "internal_state" fld =
        readField? prog.tags m (.ptr dw.stBid 0) "internal_state" fld := fun fld hf =>
    hfr.readField?_st hok hcs hsb0 (fif_field_untouched hf)
  have hnA : ∀ fld, fld ≠ "ins_h" →
      readNatField? prog.tags m3 (.ptr dw.stBid 0) "internal_state" fld =
        readNatField? prog.tags m (.ptr dw.stBid 0) "internal_state" fld :=
    fun fld hf => by unfold readNatField?; rw [hrfA fld hf]
  have hiA : ∀ fld, fld ≠ "ins_h" →
      readIntField? prog.tags m3 (.ptr dw.stBid 0) "internal_state" fld =
        readIntField? prog.tags m (.ptr dw.stBid 0) "internal_state" fld :=
    fun fld hf => by unfold readIntField?; rw [hrfA fld hf]
  have hpv32 : m3.blocks dw.prevBid = m2.blocks dw.prevBid := hmmH.2.1 _ hne_ph
  have hhd21 : m2.blocks dw.headBid = m1.blocks dw.headBid := hmmP.2.1 _ (Ne.symm hne_ph)
  have hhd10 : m1.blocks dw.headBid = m.blocks dw.headBid := hbm.otherEq _ (Ne.symm hne_sh)
  have hpv10 : m1.blocks dw.prevBid = m.blocks dw.prevBid := hbm.otherEq _ (Ne.symm hne_sp)
  have hws' : wsize = ws := Option.some.inj (rws.symm.trans hws)
  subst hws'
  have hImod : I = ssS % wsize := by
    rw [hI, wb4, wb3]
    first | exact Nat.and_two_pow_sub_one_eq_mod _ _ | exact Nat.and_pow_two_sub_one_eq_mod _ _
  have hss16 : ssS < 65536 := by
    obtain ⟨wbX, wsX, _, wzX, _, _, _, _, _, w6, w7, _, w9, _, _, _, _, _, _, _, _, _, _, _, ssX, _, lkX,
      _, _, _, _, _, _, _, _, _, _, _, _, _, q5', _, q7', _, _, _, _, _, _, _, _, _, e2', _⟩ :=
      hinv.1.2.2.2.2.2.2.2.2.2.2.2.2.1
    have e5' : ssX = ssS := Option.some.inj (q5'.symm.trans q5)
    have e7' : lkX = look := Option.some.inj (q7'.symm.trans hlk)
    have hpw : 2 ^ wbX ≤ 2 ^ 15 := Nat.pow_le_pow_right (by decide) w6
    omega
  have hW32 : W.toNat < 2 ^ 32 := W.isLt
  have hih3 : readNatField? prog.tags m3 (.ptr dw.stBid 0) "internal_state" "ins_h" = some W.toNat := by
    refine readNatField?_of_readVal_u32_bl hok (fld := "ins_h") (fd := ⟨"ins_h", 128, .typedef "uInt" (.int .u32), 4, 4⟩)
      rfl rfl ?_ hW32
    rw [readVal_eq_of_blocks_eq prog.tags ((hmmH.2.1 _ hne_sh).trans (hmmP.2.1 _ hne_sp)), hrd1,
      BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hne_spb := DeflateStateInvCore.stBid_ne_pbufBid hinv.1
  have hst3 : HeapRwBlock m3 dw.stBid 5968 8 :=
    ⟨sA, hsA, hmA.2.2.2.1.trans hk0, hmA.2.2.1.trans hrw0, by rw [hmA.1]; exact hsz0, by rw [hmA.2.1]; exact hal0⟩
  have hcore : DeflateStateInvCore prog.tags gEnv m3 (.ptr sb soff) dw := by
    refine dbB1_coreIns0 (lvl := lvl) hinv.1 hinv.2.2.1 (hfr.1 sb hsb'.1 hsb'.2.2.2.1 hsb'.2.2.1)
      (hfr.1 _ (Ne.symm hnd.1.1) hnd.2.1.2.1 hnd.2.1.1)
      (hfr.1 _ (Ne.symm hne_spb) (Ne.symm hnd.2.2.2.1) (Ne.symm hnd.2.2.1.2))
      (fun pblk' hp' => by
        rw [← hpv10] at hp'
        obtain ⟨b', hb', hme, _⟩ := hmmP.2.2 _ hp'
        exact ⟨b', by rw [hpv32]; exact hb', hme⟩)
      (fun hblk' hh' => by
        rw [← hhd10, ← hhd21] at hh'
        obtain ⟨b', hb', hme, _⟩ := hmmH.2.2 _ hh'
        exact ⟨b', hb', hme⟩)
      (fun ws' hws'' => by
        have e := Option.some.inj (rws.symm.trans hws''); subst e
        have h1 : NonPtrBytes m1 dw.prevBid (2 * wsize) := hpnp.congr_block hpv10
        have h2 : NonPtrBytes m2 dw.prevBid (2 * wsize) :=
          fw_nonPtr_mut (by rw [hpv10]; exact hpb)
            (by rw [hImod]; have := Nat.mod_lt ssS (show 0 < wsize by omega); omega)
            hmmP ⟨_, hrdP⟩ h1
        exact h2.congr_block hpv32)
      hst3 hrfA (fun off ty hlt hd => hfr.readVal_st hsb0 hlt hd) q5 hlk hlk1
      hlvl (by omega) (hix := W.toNat) (ih' := W.toNat) (oldHv := oldHv) hins0
      (fun hs' hhs' => by have e := Option.some.inj (f3.symm.trans hhs'); subst e; omega) hih3 hold hrdH
      (HB := hblk.size) (fun hs' hhs' => by have e := Option.some.inj (f3.symm.trans hhs'); subst e; exact k3)
      (fun i hi hsz => by
        rw [hothH i hi hsz, readVal_eq_of_blocks_eq prog.tags (hhd21.trans hhd10)])
      (fun ws' hws'' => by
        have e := Option.some.inj (rws.symm.trans hws''); subst e
        refine ⟨by rw [readVal_eq_of_blocks_eq prog.tags hpv32, ← hImod]; exact hrdP, fun j hj hjne => ?_⟩
        rw [readVal_eq_of_blocks_eq prog.tags hpv32, hothP j (by rw [hImod]; exact hjne) (by omega),
          readVal_eq_of_blocks_eq prog.tags hpv10])
  have hmatch : DeflateMatchInv prog.tags gEnv m3 (.ptr sb soff) dw :=
    ⟨hcore, dbB1_baseRest hrfA hinv.2.1, dbB1_idle hrfA hinv.2.2.2⟩
  -- `LibGlobalsOk` at `m3`
  obtain ⟨pblkR, hpbR', hpkR, _, hpszR, _⟩ := hpbR0
  rw [hpb, Option.some.injEq] at hpbR'; subst hpbR'
  have hlib1 := hbm.libGlobalsOk hsb0 hk0 hlibm
  have hlib2 := (dbB1_mmr_blkMut hmmP).libGlobalsOk (by rw [hpv10]; exact hpb) hpkR hlib1
  have hlib3 := (dbB1_mmr_blkMut hmmH).libGlobalsOk (by rw [hhd21, hhd10]; exact hhb) k1 hlib2
  -- prev_length ≤ 258
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, plS, _, _, _, _, _, _, hwS, _,
    _, _, _, _, _, _, _, q8, _, _, _, _, _, _, q15, _, _, _, _, _, _, _, _, c9, _⟩ :=
    hinv.1.2.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨hwv, hhwv, hhs1, hhs2, hhwle⟩ := hhw.1
  have e1 : hwv = ssS := Option.some.inj (hhs1.symm.trans q5)
  have e2 : hhwv = hwS := Option.some.inj (hhs2.symm.trans q15)
  subst hwv hhwv
  -- strict head: the old entry is below `strstart`
  have hold_lt : oldHv.toNat < ssS := by
    obtain ⟨mt, rmt⟩ : ∃ mt, readNatField? prog.tags m (.ptr dw.stBid 0) "internal_state" "matches" = some mt := by
      rcases hinv.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1 with ⟨_, _, _, _, _, _, _, _, mt, _, _, _, _, _, _, _, _, _, _, _, _,
        _, _, rmt, _⟩
      exact ⟨mt, rmt⟩
    obtain ⟨hh1, _⟩ := hinv.2.2.1.1 lvl mt hsS wsize ssS 0 hlvl rmt f3 rws q5 hins0
    obtain ⟨hv, hrv, hb⟩ := hh1 (Or.inl (by omega)) W.toNat (by omega)
    rw [hold] at hrv; injection hrv with h1; injection h1 with _ h2; subst h2
    rcases hb with hb | hb
    · exact absurd (BitVec.eq_of_toNat_eq (by simpa using hb)) hz
    · omega
  have hws512 : 2 ^ 9 ≤ wsize := by rw [wb3]; exact Nat.pow_le_pow_right (by decide) (by omega)
  have hdist : ssS - oldHv.toNat ≤ wsize - 262 := by
    have := hguard
    unfold fastDistGuard at this
    rw [dbB1_sub32 (by omega) (by omega), dbB1_sub32 (by omega) (by omega)] at this
    exact this
  have hz0 : 0 < oldHv.toNat := by
    rcases Nat.eq_zero_or_pos oldHv.toNat with h0 | h0
    · exact absurd (BitVec.eq_of_toNat_eq (by simpa using h0)) hz
    · exact h0
  have hss_nat : (BitVec.ofNat 16 ssS).toNat = ssS := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hss16]
  have hcm : (BitVec.ofNat 32 oldHv.toNat).toNat = oldHv.toNat := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hpr1 : PrevReachable prog.tags m3 dw.headBid dw.prevBid hsS wsize ssS ssS := by
    have := PrevReachable.head (tags := prog.tags) (m := m3) (headBid := dw.headBid) (prevBid := dw.prevBid)
      (hsize := hsS) (wsize := wsize) (bound := ssS) (i := W.toNat) (hv := BitVec.ofNat 16 ssS)
      (by omega) (by omega) (by omega) (by omega) hrdH
    rwa [hss_nat] at this
  have hprv3 : Sem.readVal prog.tags m3 dw.prevBid (Int64.ofNat (2 * (ssS % wsize))) (.int .u16) =
      some (.int .u16 oldHv) := by rw [readVal_eq_of_blocks_eq prog.tags hpv32, ← hImod]; exact hrdP
  have hpr2 : PrevReachable prog.tags m3 dw.headBid dw.prevBid hsS wsize ssS oldHv.toNat :=
    PrevReachable.step hpr1 hz0 (by omega) (by omega) hprv3
  refine ⟨hlib3, .ptr dw.stBid 0, BitVec.ofNat 32 oldHv.toNat, .ptr sb soff, dw, lvl, wsize, hsS, ssS, look, plS, hwS,
    rfl, rfl, hmatch, (hiA _ (by decide)).trans hlvl, by omega,
    (hnA _ (by decide)).trans rws, (hnA _ (by decide)).trans f3, (hnA _ (by decide)).trans q5,
    (hnA _ (by decide)).trans hlk, (hnA _ (by decide)).trans q8, (hnA _ (by decide)).trans q15,
    by erw [hcm]; exact hpr2, fun ma ml hma3 _ hma1 => ?_, by erw [hcm]; exact hz0, by erw [hcm]; exact hold_lt,
    by erw [hcm]; exact hdist, h3', c9, hhwle, ⟨sb, soff, rfl, hsb⟩⟩
  rw [hiA _ (by decide), hma, Option.some.injEq] at hma3
  omega

end Zlib.Proof

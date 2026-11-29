import Zlib.Proof.DeflateBlocksSlowElseGlue
import Zlib.Proof.DeflateBlocksFastInsGlue
import Zlib.Proof.DeflateBlocksSlowLmFacts
import Zlib.Proof.DeflateBlocksEmitStepI
import Zlib.Proof.DeflateBlocksSlowLmPP

/-!
# `deflate_slow` else arm: the memory-level obligation `SlowElseMemObl` (`Zlib.Proof.DeflateBlocksSlowElseMem`)

The else arm (`match_available = 1; strstart++; lookahead--`, no symbol) after the optional
`INSERT_STRING`, the `prev_*` / `match_length := 2` writes and the `longest_match` effect.
-/

namespace Zlib.Proof

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate
open Zlib.Proof.TreesCore Zlib.Proof.TreesBuild

set_option maxRecDepth 200000
set_option maxHeartbeats 4000000

/-- Fields the else-arm chain may change. -/
def dbG3_L8 : List String :=
  ["match_length", "lookahead", "strstart", "ins_h", "match_start", "match_available", "prev_length", "prev_match"]

/-- State-block bytes the else-arm chain may change: `ins_h` and the lazy-match fields 160..188. -/
def dbG3_Mod (i : Nat) : Prop := (128 ≤ i ∧ i < 132) ∨ (160 ≤ i ∧ i < 188)

private theorem dbG3_fields_disjoint :
    internalStateSchema.fields.all (fun f =>
      decide (f.name ∈ dbG3_L8) ||
      ((decide (f.off + f.sz ≤ 128) || decide (132 ≤ f.off)) &&
        (decide (f.off + f.sz ≤ 160) || decide (188 ≤ f.off)))) = true := by
  decide

theorem dbG3_untouched {fld : String} (hnf : fld ∉ dbG3_L8) :
    ∀ fd ∈ internalStateSchema.fields, fd.name = fld → ∀ j < fd.sz, ¬ dbG3_Mod (fd.off + j) := by
  intro fd hmem hname j hj hmod
  subst hname
  have := List.all_eq_true.mp dbG3_fields_disjoint fd hmem
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at this
  unfold dbG3_Mod at hmod
  rcases this with h | ⟨h1 | h1, h2 | h2⟩
  · exact hnf h
  all_goals omega

/-- Core invariant after the else arm (no symbol), with the hash effect given abstractly. -/
theorem dbG3_core {tags : TypeEnv} {gEnv : Env} {m1 m2 : Mem} {sb : BlockId} {soff : Int64}
    {dw : DeflateWitness} {look ss : Nat} {lvl : Int}
    (hc : DeflateStateInvCore tags gEnv m1 (.ptr sb soff) dw)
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
    (hrf : ∀ fld, fld ∉ dbG3_L8 →
      readField? tags m2 (.ptr dw.stBid 0) "internal_state" fld =
        readField? tags m1 (.ptr dw.stBid 0) "internal_state" fld)
    (hrv : ∀ (off : Nat) (ty : CTy), 188 ≤ off → off < 2 ^ 63 →
      Sem.readVal tags m2 dw.stBid (Int64.ofNat off) ty = Sem.readVal tags m1 dw.stBid (Int64.ofNat off) ty)
    {ml2 ms2 pl2 pm2 : Nat}
    (hml2 : readNatField? tags m2 (.ptr dw.stBid 0) "internal_state" "match_length" = some ml2) (hml2le : ml2 ≤ 258)
    (hms2 : readNatField? tags m2 (.ptr dw.stBid 0) "internal_state" "match_start" = some ms2)
    (hpl2 : readNatField? tags m2 (.ptr dw.stBid 0) "internal_state" "prev_length" = some pl2) (hpl2le : pl2 ≤ 258)
    (hpm2 : readNatField? tags m2 (.ptr dw.stBid 0) "internal_state" "prev_match" = some pm2)
    (hma2 : readIntField? tags m2 (.ptr dw.stBid 0) "internal_state" "match_available" = some 1)
    (hlk1 : readNatField? tags m1 (.ptr dw.stBid 0) "internal_state" "lookahead" = some look) (hlk0 : 1 ≤ look)
    (hlk2 : readNatField? tags m2 (.ptr dw.stBid 0) "internal_state" "lookahead" = some (look - 1))
    (hss1 : readNatField? tags m1 (.ptr dw.stBid 0) "internal_state" "strstart" = some ss)
    (hss2 : readNatField? tags m2 (.ptr dw.stBid 0) "internal_state" "strstart" = some (ss + 1))
    (hdiff : ∀ bks, readIntField? tags m1 (.ptr dw.stBid 0) "internal_state" "block_start" = some bks →
      ((ss + 1 : Nat) : Int) - bks ≤ 2 ^ 30)
    (hd12 : ∀ ws, readNatField? tags m1 (.ptr dw.stBid 0) "internal_state" "w_size" = some ws → 3 ≤ ml2 →
      1 ≤ (BitVec.ofNat 32 (ss + 1) - 1#32 - BitVec.ofNat 32 ms2).toNat ∧
      (BitVec.ofNat 32 (ss + 1) - 1#32 - BitVec.ofNat 32 ms2).toNat ≤ ws - 262)
    (hlvl : readIntField? tags m1 (.ptr dw.stBid 0) "internal_state" "level" = some lvl) (hlvl0 : 0 < lvl)
    {ih' : Nat}
    (hhs : ∀ hs, readNatField? tags m1 (.ptr dw.stBid 0) "internal_state" "hash_size" = some hs → ih' < hs)
    (hih2 : readNatField? tags m2 (.ptr dw.stBid 0) "internal_state" "ins_h" = some ih')
    (hHash : ∀ hs ws, readNatField? tags m1 (.ptr dw.stBid 0) "internal_state" "hash_size" = some hs →
      readNatField? tags m1 (.ptr dw.stBid 0) "internal_state" "w_size" = some ws →
      ValidPrevChain tags m2 dw.headBid dw.prevBid hs ws (ss + 1) ∧
      ∀ i < hs, ∃ hv : BitVec 16,
        Sem.readVal tags m2 dw.headBid (Int64.ofNat (2 * i)) (.int .u16) = some (.int .u16 hv) ∧ hv.toNat < 2 * ws) :
    DeflateStateInvCore tags gEnv m2 (.ptr sb soff) dw := by
  have hn : ∀ fld, fld ∉ dbG3_L8 →
      readNatField? tags m2 (.ptr dw.stBid 0) "internal_state" fld =
        readNatField? tags m1 (.ptr dw.stBid 0) "internal_state" fld :=
    fun fld hf => by unfold readNatField?; rw [hrf fld hf]
  have hi : ∀ fld, fld ∉ dbG3_L8 →
      readIntField? tags m2 (.ptr dw.stBid 0) "internal_state" fld =
        readIntField? tags m1 (.ptr dw.stBid 0) "internal_state" fld :=
    fun fld hf => by unfold readIntField?; rw [hrf fld hf]
  have hzs : ∀ fld, readField? tags m2 (.ptr sb soff) "z_stream_s" fld =
      readField? tags m1 (.ptr sb soff) "z_stream_s" fld := fun _ => readField?_congr_block tags hsb
  have hR : ∀ off ty, 188 ≤ off → off < 2 ^ 63 →
      Sem.readVal tags m2 dw.stBid (Int64.ofNat off) ty = Sem.readVal tags m1 dw.stBid (Int64.ofNat off) ty :=
    fun off ty h1 h2 => hrv off ty h1 h2
  rcases hc with ⟨hnd, _hhst, hs1, hs2, hs3, hop, had, hstrm_f, hstat, hwrap, hgz0, hsc,
    hw, hpbuf, hdesc, htr, hlt, hdt, hblt, hblc, hdep, _, hsym⟩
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
      have hlt2 := hhs hs f3
      refine ⟨ih', hb, hs, hm, hsh, hblk', hih2, (hn "hash_bits" (by decide)).trans f2,
        (hn "hash_size" (by decide)).trans f3, (hn "hash_mask" (by decide)).trans f4,
        (hn "hash_shift" (by decide)).trans f5,
        g1, g2, g3, g4, g5, g6, hlt2,
        (hrf "head" (by decide)).trans f6, hmb', hme.2.2.2.1.trans k1, hme.2.2.1.trans k2,
        by rw [hme.1]; exact k3, by rw [hme.2.1]; exact k4, by rw [hme.2.2.2.2]; exact k5, fun i hi' => ?_⟩
      exact (hHash hs ws f3 r2).2 i hi'
    · rcases hpos with ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14, p15, wblk1,
        q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15,
        c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, hmwb1, hbytes1⟩
      have e5 : p5 = ss := Option.some.inj (q5.symm.trans hss1)
      have e7 : p7 = look := Option.some.inj (q7.symm.trans hlk1)
      subst e5 e7
      have hd := hdiff p1 q1
      exact ⟨p1, ml2, pm2, 1, p5 + 1, ms2, p7 - 1, pl2, p9, p10, p11, p12, p13, p14, p15, wblk1,
        (hi "block_start" (by decide)).trans q1, hml2, hpm2, hma2,
        hss2, hms2, hlk2, hpl2,
        (hn "max_chain_length" (by decide)).trans q9, (hn "max_lazy_match" (by decide)).trans q10,
        (hn "good_match" (by decide)).trans q11, (hi "nice_match" (by decide)).trans q12,
        (hn "insert" (by decide)).trans q13, (hi "slid" (by decide)).trans q14,
        (hn "high_water" (by decide)).trans q15,
        by omega, by omega, c3, by omega, by omega, by push_cast at hd ⊢; omega, Or.inr rfl,
        fun _ => by omega, hpl2le, hml2le, c11,
        fun h => hd12 ws r2 h.2, hwin ▸ hmwb1, hbytes1⟩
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
    rw [hss2] at f6
    have e6 := Option.some.inj f6; subst e6
    have elv := Option.some.inj (hlvl.symm.trans f1); subst elv
    refine ⟨fun _ => (hHash hs ws f5 f4).1, fun ha => absurd ha.1 (by omega)⟩
  · rcases hsym with ⟨lb, sn, ol, sl, pblk, r1, r2, r3, r4, hpb1, e1, e2, e3, hd, hl, hdd, hbl⟩
    exact ⟨lb, sn, ol, sl, pblk, (hn "lit_bufsize" (by decide)).trans r1, (hn "sym_next" (by decide)).trans r2,
      (hn "opt_len" (by decide)).trans r3, (hn "static_len" (by decide)).trans r4, hpbE ▸ hpb1, e1, e2, e3, hd,
      fun i hi' => by rw [hR _ _ (by omega) (by omega)]; exact hl i hi',
      fun i hi' => by rw [hR _ _ (by omega) (by omega)]; exact hdd i hi',
      fun i hi' => by rw [hR _ _ (by omega) (by omega)]; exact hbl i hi'⟩

/-- `DeflateStateRestExtra` after the else arm. -/
theorem dbG3_rest {tags : TypeEnv} {m1 m2 : Mem} {dw : DeflateWitness}
    {look ss ml1 ml2 ins1 : Nat} {ma1 lvl stg : Int}
    (h : DeflateStateRestExtra tags m1 dw)
    (hrf : ∀ fld, fld ∉ dbG3_L8 →
      readField? tags m2 (.ptr dw.stBid 0) "internal_state" fld =
        readField? tags m1 (.ptr dw.stBid 0) "internal_state" fld)
    (hml1 : readNatField? tags m1 (.ptr dw.stBid 0) "internal_state" "match_length" = some ml1)
    (hma1 : readIntField? tags m1 (.ptr dw.stBid 0) "internal_state" "match_available" = some ma1)
    (hml2 : readNatField? tags m2 (.ptr dw.stBid 0) "internal_state" "match_length" = some ml2) (hmlk : 3 ≤ ml2 → ml2 ≤ look)
    (hma2 : readIntField? tags m2 (.ptr dw.stBid 0) "internal_state" "match_available" = some 1)
    (hlk1 : readNatField? tags m1 (.ptr dw.stBid 0) "internal_state" "lookahead" = some look) (hlk0 : 1 ≤ look)
    (hlk2 : readNatField? tags m2 (.ptr dw.stBid 0) "internal_state" "lookahead" = some (look - 1))
    (hss1 : readNatField? tags m1 (.ptr dw.stBid 0) "internal_state" "strstart" = some ss)
    (hss2 : readNatField? tags m2 (.ptr dw.stBid 0) "internal_state" "strstart" = some (ss + 1))
    (hins1 : readNatField? tags m1 (.ptr dw.stBid 0) "internal_state" "insert" = some ins1)
    (hbs : ∀ bks, readIntField? tags m1 (.ptr dw.stBid 0) "internal_state" "block_start" = some bks →
      bks ≤ (ss : Int))
    (hlvl : readIntField? tags m1 (.ptr dw.stBid 0) "internal_state" "level" = some lvl) (hlvl4 : 4 ≤ lvl)
    (hstg : readIntField? tags m1 (.ptr dw.stBid 0) "internal_state" "strategy" = some stg)
    (hstg2 : stg ≠ 2 ∧ stg ≠ 3)
    (hlf : ∃ lf, readIntField? tags m1 (.ptr dw.stBid 0) "internal_state" "last_flush" = some lf ∧ lf ≠ -2)
    (hHashS : ∀ hs, readNatField? tags m1 (.ptr dw.stBid 0) "internal_state" "hash_size" = some hs →
      ∀ i < hs, ∃ hv : BitVec 16,
        Sem.readVal tags m2 dw.headBid (Int64.ofNat (2 * i)) (.int .u16) = some (.int .u16 hv) ∧
        (hv.toNat = 0 ∨ hv.toNat + ins1 < ss + 1))
    (hA2Hz : ∀ hs, readNatField? tags m1 (.ptr dw.stBid 0) "internal_state" "hash_size" = some hs →
      ∀ i < hs, ∃ hv : BitVec 16,
        Sem.readVal tags m2 dw.headBid (Int64.ofNat (2 * i)) (.int .u16) = some (.int .u16 hv) ∧
        (hv.toNat = 0 ∨ hv.toNat + 3 ≤ ss + look)) :
    DeflateStateRestExtra tags m2 dw := by
  rcases h with ⟨⟨hbi, hgz, hmatch⟩, _, _⟩
  have hn : ∀ fld, fld ∉ dbG3_L8 →
      readNatField? tags m2 (.ptr dw.stBid 0) "internal_state" fld =
        readNatField? tags m1 (.ptr dw.stBid 0) "internal_state" fld :=
    fun fld hf => by unfold readNatField?; rw [hrf fld hf]
  have hi : ∀ fld, fld ∉ dbG3_L8 →
      readIntField? tags m2 (.ptr dw.stBid 0) "internal_state" fld =
        readIntField? tags m1 (.ptr dw.stBid 0) "internal_state" fld :=
    fun fld hf => by unfold readIntField?; rw [hrf fld hf]
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · intro st bv h1 h2
    rw [hi "status" (by decide)] at h1; rw [hi "bi_valid" (by decide)] at h2
    exact hbi st bv h1 h2
  · intro hz st h1
    rw [hrf "gzhead" (by decide)] at hz; rw [hi "status" (by decide)] at h1
    exact hgz hz st h1
  · intro ml ma lk lv sg lf bs ss' ins f1 f2 f3 f4 f5 f6 f7 f8 f9
    rw [hml2] at f1; rw [hlk2] at f3; rw [hss2] at f8; rw [hma2] at f2
    rw [hi "level" (by decide)] at f4
    rw [hi "strategy" (by decide)] at f5; rw [hi "last_flush" (by decide)] at f6
    rw [hi "block_start" (by decide)] at f7; rw [hn "insert" (by decide)] at f9
    have e1 := Option.some.inj f1; have e2 := Option.some.inj f2
    have e3 := Option.some.inj f3; have e8 := Option.some.inj f8
    subst e1 e2 e3 e8
    have elv := Option.some.inj (hlvl.symm.trans f4)
    have esg := Option.some.inj (hstg.symm.trans f5)
    obtain ⟨lf0, hlf0, hne⟩ := hlf
    have elf := Option.some.inj (hlf0.symm.trans f6)
    have hb := hbs bs f7
    have ei := Option.some.inj (hins1.symm.trans f9)
    subst elv esg elf ei
    refine ⟨fun h3 => ⟨rfl, by have := hmlk h3; omega⟩, fun _ => ⟨hlvl4, hstg2.1, hstg2.2, hne, by push_cast; omega⟩, fun h3 => ?_⟩
    exact (hmatch ml1 ma1 look lvl stg lf0 bs ss ins1 hml1 hma1 hlk1 hlvl hstg hlf0 f7 hss1 hins1).2.2 (by omega)
  · intro lv mt hs ws ss' ins f1 f2 f3 f4 f5 f6
    rw [hss2] at f5
    rw [hi "level" (by decide)] at f1; rw [hn "matches" (by decide)] at f2
    rw [hn "hash_size" (by decide)] at f3; rw [hn "w_size" (by decide)] at f4
    rw [hn "insert" (by decide)] at f6
    have e5 := Option.some.inj f5; subst e5
    have elv := Option.some.inj (hlvl.symm.trans f1); subst elv
    have ei := Option.some.inj (hins1.symm.trans f6); subst ei
    exact ⟨fun _ i hi' => hHashS hs f3 i hi', fun ha => absurd ha.1 (by omega)⟩
  · intro lv mt hs ws ss' lk' f1 f2 f3 f4 f5 f6
    rw [hss2] at f5; rw [hlk2] at f6
    rw [hi "level" (by decide)] at f1; rw [hn "matches" (by decide)] at f2
    rw [hn "hash_size" (by decide)] at f3; rw [hn "w_size" (by decide)] at f4
    have e5 := Option.some.inj f5; have e6 := Option.some.inj f6; subst e5 e6
    have elv := Option.some.inj (hlvl.symm.trans f1); subst elv
    refine ⟨fun _ i hi' => ?_, fun ha => absurd ha.1 (by omega)⟩
    obtain ⟨hv, hrv, hc⟩ := hA2Hz hs f3 i hi'
    exact ⟨hv, hrv, by omega⟩
  · intro lk lv lf bs ss' f1 f2 f3 f4 f5
    rw [hi "level" (by decide)] at f2; rw [hi "last_flush" (by decide)] at f3
    obtain ⟨lf0, hlf0, hne⟩ := hlf
    have elv := Option.some.inj (hlvl.symm.trans f2)
    have elf := Option.some.inj (hlf0.symm.trans f3)
    exact ⟨fun h0 => absurd h0 (by omega), fun h2 => absurd h2 (by omega)⟩

/-- (A2) `dbA2_LoopX` across the else arm (`strstart += 1`, `match_available := 1`, no symbol). -/
theorem dbA2_loopX_else {tags : TypeEnv} {m1 m2 : Mem} {stBid : BlockId} {ss : Nat}
    (hx : dbA2_LoopX tags m1 stBid)
    (hf : ∀ fld, fld ∈ (["block_start", "sym_next", "status", "last_flush"] : List String) →
      readField? tags m2 (.ptr stBid 0) "internal_state" fld = readField? tags m1 (.ptr stBid 0) "internal_state" fld)
    (hss1 : readNatField? tags m1 (.ptr stBid 0) "internal_state" "strstart" = some ss)
    (hss2 : readNatField? tags m2 (.ptr stBid 0) "internal_state" "strstart" = some (ss + 1))
    (hma1 : ∃ ma, readIntField? tags m1 (.ptr stBid 0) "internal_state" "match_available" = some ma)
    (hpl1 : ∃ pl, readNatField? tags m1 (.ptr stBid 0) "internal_state" "prev_length" = some pl)
    (hma2 : readIntField? tags m2 (.ptr stBid 0) "internal_state" "match_available" = some 1)
    (h9 : ∀ pl, readNatField? tags m2 (.ptr stBid 0) "internal_state" "prev_length" = some pl → 3 ≤ pl →
      ∀ ml, readNatField? tags m2 (.ptr stBid 0) "internal_state" "match_length" = some ml → pl < ml) :
    dbA2_LoopX tags m2 stBid := by
  intro sn ss' bs ma pl st lf h1 h2 h3 h4 h5 h7 h8
  have e2 := Option.some.inj (hss2.symm.trans h2); subst e2
  have e4 := Option.some.inj (hma2.symm.trans h4); subst e4
  unfold readNatField? at h1; unfold readIntField? at h3 h7 h8
  rw [hf "sym_next" (by simp)] at h1; rw [hf "block_start" (by simp)] at h3
  rw [hf "status" (by simp)] at h7; rw [hf "last_flush" (by simp)] at h8
  obtain ⟨ma1, hma1⟩ := hma1; obtain ⟨pl1, hpl1⟩ := hpl1
  obtain ⟨_, xle, _, _, x7, _, _, x10⟩ := hx sn ss bs ma1 pl1 st lf h1 hss1 h3 hma1 hpl1 h7 h8
  exact ⟨Or.inr rfl, by push_cast; omega, fun _ => by push_cast; omega, fun _ => by push_cast; omega, x7,
    fun h => absurd h (by decide), fun _ h3' ml hml => h9 pl h5 h3' ml hml, x10⟩

/-- The step relation and the slow pre at the else-arm exit (no symbol, `strstart += 1`,
`match_available := 1`; `head` / `prev` may have changed by one insert). -/
theorem dbG3_step_pre2 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m1 m2 : Mem} {os : OSState} {stBid : BlockId} {flush : BitVec IntKind.i32.bits}
    {look ss : Nat}
    (hp : DeflateSlowPre2 prog gEnv m0 os0 m1 os [.ptr stBid 0, .int .i32 flush])
    (hlib2 : LibGlobalsOk prog gEnv m0 os0 m2 os)
    (heff : ∀ (sb : BlockId) (soff : Int64) (dw : DeflateWitness), dw.stBid = stBid →
      DeflateStateInv prog.tags gEnv m1 (.ptr sb soff) dw →
      LocalEffect m1 m2 os os [] (fun b => b = dw.stBid ∨ b = dw.pbufBid ∨ b = dw.headBid ∨ b = dw.prevBid) (fun _ => False) (fun _ => False))
    (hinv2 : ∀ sb soff dw, dw.stBid = stBid → DeflateStateInv prog.tags gEnv m1 (.ptr sb soff) dw →
      DeflateStateInv prog.tags gEnv m2 (.ptr sb soff) dw)
    (hrf : ∀ fld, fld ∉ dbG3_L8 →
      readField? prog.tags m2 (.ptr stBid 0) "internal_state" fld =
        readField? prog.tags m1 (.ptr stBid 0) "internal_state" fld)
    (hlk1 : readNatField? prog.tags m1 (.ptr stBid 0) "internal_state" "lookahead" = some look)
    (hlk2 : readNatField? prog.tags m2 (.ptr stBid 0) "internal_state" "lookahead" = some (look - 1))
    (hss1 : readNatField? prog.tags m1 (.ptr stBid 0) "internal_state" "strstart" = some ss)
    (hss2 : readNatField? prog.tags m2 (.ptr stBid 0) "internal_state" "strstart" = some (ss + 1))
    {ma1 : Nat} (hma1 : readNatField? prog.tags m1 (.ptr stBid 0) "internal_state" "match_available" = some ma1)
    (hma2 : readNatField? prog.tags m2 (.ptr stBid 0) "internal_state" "match_available" = some 1)
    (hk2 : 1 ≤ look)
    (hI2 : ∀ bs sn se, readIntField? prog.tags m1 (.ptr stBid 0) "internal_state" "block_start" = some bs →
      readNatField? prog.tags m1 (.ptr stBid 0) "internal_state" "sym_next" = some sn →
      readNatField? prog.tags m1 (.ptr stBid 0) "internal_state" "sym_end" = some se →
      (ss : Int) - bs + 86 * ((se : Int) - sn) ≤ 1073741824)
    (hA2ma : readIntField? prog.tags m2 (.ptr stBid 0) "internal_state" "match_available" = some 1)
    (hA2_9 : ∀ pl, readNatField? prog.tags m2 (.ptr stBid 0) "internal_state" "prev_length" = some pl → 3 ≤ pl →
      ∀ ml, readNatField? prog.tags m2 (.ptr stBid 0) "internal_state" "match_length" = some ml → pl < ml) :
    DeflateBlockStep prog gEnv m0 os0 m1 os [.ptr stBid 0, .int .i32 flush] m2 ∧
    DeflateSlowPre2 prog gEnv m0 os0 m2 os [.ptr stBid 0, .int .i32 flush] := by
  rcases hp with ⟨⟨⟨hlib, sPtr, flush', strmPtr, sb, soff, dw, nI, nO, aI, aO, hargs, hsp, hstrm, hf0, hf5,
      htc, hinv, hstatus, hti, hto, hlvl_or, hpo, hpend, hsb, hfresh, hm0sb, hsberr,
      r_ni, r_ai, r_no, r_ao, haO, hwr, hdisj, hin_or⟩, sP2, fl2, lvl, hargs2, hlvl, hlvl0⟩,
      stB3, fl3, hargs3, hx, hM22⟩
  subst hsp hstrm
  have hA : stBid = dw.stBid ∧ flush = flush' := by
    simp only [List.cons.injEq, Val.ptr.injEq, Val.int.injEq, heq_eq_eq, true_and, and_true] at hargs
    exact hargs
  obtain ⟨hA1, hA2⟩ := hA
  subst stBid flush'
  obtain ⟨rfl, -⟩ := List.cons.inj hargs2
  have e3 := (List.cons.inj hargs3).1
  injection e3 with e3a _
  subst e3a
  have hinvM2 := hinv2 sb soff dw rfl hinv
  have heff' := heff sb soff dw rfl hinv
  have hsb' := hsb
  simp only [DeflateWitness.ownedList, List.mem_cons, List.not_mem_nil, or_false, not_or] at hsb'
  have hunch : ∀ b, (m1.blocks b).isSome = true → b ≠ dw.stBid → b ≠ dw.pbufBid → b ≠ dw.headBid →
      b ≠ dw.prevBid → m2.blocks b = m1.blocks b := fun b hs h1 h2 h3 h4 =>
    heff'.2.2.1 b hs (touchesBlock_nil _) (by rintro (e | e | e | e) <;> contradiction) id
  rcases htc with ⟨_, _, sblk, hpeq, hsblk, hsperm, hsin, hsal⟩; cases hpeq
  have hsb2 : m2.blocks sb = m1.blocks sb := hunch sb (by simp [hsblk]) hsb'.1 hsb'.2.2.2.2 hsb'.2.2.2.1 hsb'.2.2.1
  have hzs : ∀ fld, readField? prog.tags m2 (.ptr sb soff) "z_stream_s" fld =
      readField? prog.tags m1 (.ptr sb soff) "z_stream_s" fld := fun _ => readField?_congr_block _ hsb2
  have hzsN : ∀ fld, readNatField? prog.tags m2 (.ptr sb soff) "z_stream_s" fld =
      readNatField? prog.tags m1 (.ptr sb soff) "z_stream_s" fld := fun _ => readNatField?_congr_block _ hsb2
  have hzsI : ∀ fld, readIntField? prog.tags m2 (.ptr sb soff) "z_stream_s" fld =
      readIntField? prog.tags m1 (.ptr sb soff) "z_stream_s" fld := fun _ => readIntField?_congr_block _ hsb2
  have hn : ∀ fld, fld ∉ dbG3_L8 →
      readNatField? prog.tags m2 (.ptr dw.stBid 0) "internal_state" fld =
        readNatField? prog.tags m1 (.ptr dw.stBid 0) "internal_state" fld :=
    fun fld hf => by unfold readNatField?; rw [hrf fld hf]
  have hi : ∀ fld, fld ∉ dbG3_L8 →
      readIntField? prog.tags m2 (.ptr dw.stBid 0) "internal_state" fld =
        readIntField? prog.tags m1 (.ptr dw.stBid 0) "internal_state" fld :=
    fun fld hf => by unfold readIntField?; rw [hrf fld hf]
  have hlz : (lvl == 0) = false := beq_false_of_ne (by omega)
  have hS : ∀ b, (b = dw.stBid ∨ b = dw.pbufBid ∨ b = dw.headBid ∨ b = dw.prevBid) →
      (b = sb ∨ b ∈ dw.ownedList ∨ (aO < aO ∧ PtrBlock nO = some b)) := by
    rintro b (h | h | h | h) <;> subst h <;> simp [DeflateWitness.ownedList]
  have hfpS := LocalEffect.to_framePreserved heff' (allowed := fun b => b = dw.stBid ∨ b = dw.pbufBid ∨ b = dw.headBid ∨ b = dw.prevBid)
    (fun _ _ hna => ⟨touchesBlock_nil _, hna, id⟩) (fun _ _ _ => id)
  have hfpS' : FramePreserved m1 m2 (fun b => b = sb ∨ b ∈ dw.ownedList ∨ (aO < aO ∧ PtrBlock nO = some b)) :=
    ⟨fun b hs hna => hfpS.1 b hs (fun h => hna (hS b h)),
     fun b blk h0 h1 hna => hfpS.2 b blk h0 h1 (fun h => hna (hS b h))⟩
  refine ⟨⟨hlib2, flush, sb, soff, dw, nI, nI, nO, nO, aI, aI, aO, aO, rfl, hinv, hinvM2,
    fun h => h.congr_block hsb2, hzs "msg", r_ni, r_ai, r_no, r_ao,
    (hzs _).trans r_ni, (hzsN _).trans r_ai, (hzs _).trans r_no, (hzsN _).trans r_ao,
    Nat.le_refl _, Nat.le_refl _, fun _ => rfl, fun h => absurd h (Nat.lt_irrefl _), fun _ => rfl,
    fun h => absurd h (Nat.lt_irrefl _), ?_, fun fld hm => hrf fld ?_,
    PreservesOutsideRange.of_blocks_eq hsb2, ?_, localEffect_tighten_gen heff' hfpS'⟩, ?_⟩
  · rcases Nat.lt_or_ge ma1 1 with hm0 | hm1
    · refine Or.inr ⟨?_, rfl⟩
      have e : ma1 = 0 := by omega
      subst e
      unfold deflateEmitTuple
      simp only [hn "sym_next" (by decide), hi "status" (by decide), hi "wrap" (by decide),
        hn "pending" (by decide), hi "last_flush" (by decide), hi "block_start" (by decide),
        hma1, hma2, hi "level" (by decide),
        hlk1, hlk2, hlvl, Option.getD_some, hlz, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      refine Prod.ext ?_ rfl
      dsimp only
      omega
    · refine Or.inl (Or.inl ?_)
      unfold deflateEmitTuple
      simp only [hma1, hma2, hi "level" (by decide),
        hlk1, hlk2, hlvl, Option.getD_some, hlz, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      omega
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hm ⊢
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  · refine ⟨heff'.1, fun b blk hb hk => ?_⟩
    have hnst : b ≠ dw.stBid := by
      rintro rfl; obtain ⟨s0, hs0, hk0, _⟩ := hinv.1.2.1; rw [hs0] at hb; cases hb; rw [hk] at hk0; cases hk0
    have hnpb : b ≠ dw.pbufBid := by
      rintro rfl
      obtain ⟨p0, hp0, hk0, _⟩ := hinv.1.owned_heap dw.pbufBid (by simp [DeflateWitness.ownedList])
      rw [hp0] at hb; cases hb; rw [hk] at hk0; cases hk0
    have hnhd : b ≠ dw.headBid := by
      rintro rfl
      obtain ⟨p0, hp0, hk0, _⟩ := hinv.1.owned_heap dw.headBid (by simp [DeflateWitness.ownedList])
      rw [hp0] at hb; cases hb; rw [hk] at hk0; cases hk0
    have hnpv : b ≠ dw.prevBid := by
      rintro rfl
      obtain ⟨p0, hp0, hk0, _⟩ := hinv.1.owned_heap dw.prevBid (by simp [DeflateWitness.ownedList])
      rw [hp0] at hb; cases hb; rw [hk] at hk0; cases hk0
    have := hunch b (by simp [hb]) hnst hnpb hnhd hnpv
    exact ⟨fun _ => this.trans hb, blk, this.trans hb, hk⟩
  -- `DeflateFastPre2` at `m2`
  have hwr2 : aO = 0 ∨ Writable m2 nO aO := by
    rcases hwr with h0 | ⟨ob, ooff, oblk, hnOeq, hob, hoperm, hoin⟩
    · exact Or.inl h0
    rcases hdisj with h0 | hdisj
    · exact Or.inl h0
    subst hnOeq
    have hob_n := hdisj ob rfl
    simp only [DeflateWitness.ownedList, List.mem_cons, List.not_mem_nil, or_false, not_or] at hob_n
    have hob2 : m2.blocks ob = m1.blocks ob := hunch ob (by simp [hob]) hob_n.1.1 hob_n.1.2.2.2.2 hob_n.1.2.2.2.1 hob_n.1.2.2.1
    exact Or.inr ⟨ob, ooff, oblk, rfl, hob2.trans hob, hoperm, hoin⟩
  have hFP : dbA1_LevelPosPreO prog gEnv m0 os0 m2 os [.ptr dw.stBid 0, .int .i32 flush] := by
    refine ⟨⟨hlib2, .ptr dw.stBid 0, flush, .ptr sb soff, sb, soff, dw, nI, nO, aI, aO,
        rfl, rfl, rfl, hf0, hf5, ⟨sb, soff, sblk, rfl, hsb2.trans hsblk, hsperm, hsin, hsal⟩, hinvM2,
        ?_, ?_, ?_, ?_, (hrf "pending_out" (by decide)).trans hpo, (hn "pending" (by decide)).trans hpend,
        hsb, hfresh, hm0sb, hsberr, (hzs _).trans r_ni, (hzsN _).trans r_ai, (hzs _).trans r_no,
        (hzsN _).trans r_ao, haO, hwr2, hdisj, ?_⟩,
      .ptr dw.stBid 0, flush, lvl, rfl, (hi "level" (by decide)).trans hlvl, hlvl0⟩
    · obtain ⟨st, h1, h2⟩ := hstatus
      exact ⟨st, (hi "status" (by decide)).trans h1, h2⟩
    · obtain ⟨t, ht⟩ := hti; exact ⟨t, (hzsN _).trans ht⟩
    · obtain ⟨t, ht⟩ := hto; exact ⟨t, (hzsN _).trans ht⟩
    · rcases hlvl_or with ⟨l, hl, hl0⟩ | ⟨dt, hdt⟩
      · exact Or.inl ⟨l, (hi "level" (by decide)).trans hl, hl0⟩
      · exact Or.inr ⟨dt, (hzsI _).trans hdt⟩
    · rcases hin_or with h0 | ⟨⟨ib, ioff, iblk, hpi, hib, hiin, hiby⟩, hdI, hne⟩
      · exact Or.inl h0
      · subst hpi
        have hib_n := hdI ib rfl
        simp only [DeflateWitness.ownedList, List.mem_cons, List.not_mem_nil, or_false, not_or] at hib_n
        have hib2 : m2.blocks ib = m1.blocks ib := hunch ib (by simp [hib]) hib_n.1.1 hib_n.1.2.2.2.2 hib_n.1.2.2.2.1 hib_n.1.2.2.1
        exact Or.inr ⟨⟨ib, ioff, iblk, rfl, hib2.trans hib, hiin, hiby⟩, hdI, hne⟩
  refine ⟨hFP, dw.stBid, flush, rfl, ?_, hM22.of_fields (hi "level" (by decide)) (hi "strategy" (by decide))⟩
  obtain ⟨⟨lf, hlf, hlf2⟩, hx2, _, hx4, hx5⟩ := hx
  have hA2X : dbA2_LoopX prog.tags m2 dw.stBid := by
    rcases hinv.1.2.2.2.2.2.2.2.2.2.2.2.2.1 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      _, _, _, maS, _, _, _, plS, _, _, _, _, _, _, _, _, _, _, _, q4, _, _, _, q8, _⟩
    refine dbA2_loopX_else hx5 (fun fld hm => hrf fld (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with rfl | rfl | rfl | rfl <;> decide)) hss1 hss2 ⟨maS, q4⟩ ⟨plS, q8⟩ hA2ma hA2_9
  refine ⟨⟨lf, (hi "last_flush" (by decide)).trans hlf, hlf2⟩, fun sn' se' h1 h2 => ?_,
    fun ss' bs sn' se' h1 h2 h3 h4 => ?_, fun bv hb => hx4 bv ((hi "bi_valid" (by decide)).symm.trans hb), hA2X⟩
  · rw [hn "sym_next" (by decide)] at h1; rw [hn "sym_end" (by decide)] at h2
    exact hx2 sn' se' h1 h2
  · rw [hss2] at h1; rw [hi "block_start" (by decide)] at h2; rw [hn "sym_next" (by decide)] at h3
    rw [hn "sym_end" (by decide)] at h4
    have e1 := Option.some.inj h1
    subst e1
    exact ⟨1, hA2ma, by decide, by decide, by have := hI2 bs sn' se' h2 h3 h4; push_cast; omega⟩

/-- An `int` field read with a nonnegative value also reads as a `Nat`. -/
theorem dbG3_nat_of_int {tags : TypeEnv} {m : Mem} {p : Val} {st fld : String} {z : Int}
    (h : readIntField? tags m p st fld = some z) (hz : 0 ≤ z) :
    readNatField? tags m p st fld = some z.toNat := by
  unfold readIntField? at h
  unfold readNatField?
  cases hr : readField? tags m p st fld with
  | none => rw [hr] at h; cases h
  | some v =>
    rw [hr] at h
    rcases v with _ | _ | ⟨k, bv⟩ | _ | _ | _ | _
    all_goals simp only [bind, Option.bind, reduceCtorEq, Option.some.injEq] at h
    simp only [bind, Option.bind]
    subst h
    have key : bv.toNat = bv.toInt.toNat := by
      have hc := BitVec.toInt_eq_toNat_cond bv
      have hl := bv.isLt
      split at hc <;> omega
    split
    · rw [key]
    · first | rfl | simp [hz]

/-- A `u32` (typedef) field read at its offset. -/
theorem dbG3_nat_u32 {tags : TypeEnv} {m : Mem} {b : BlockId} {fld nm : String} {fd : FieldDesc} {n : Nat}
    (hok : StructLayoutOK tags internalStateSchema)
    (hf : internalStateSchema.field? fld = some fd)
    (hfty : fd.ty = .typedef nm (.int .u32))
    (hrv : Sem.readVal tags m b (Int64.ofNat fd.off) (.int .u32) = some (.int .u32 (BitVec.ofNat 32 n))) :
    readNatField? tags m (.ptr b 0) "internal_state" fld = some (n % 2 ^ 32) := by
  have hfl := hok.fieldLayoutSome fd (StructSchema.field?_mem hf).1
  rw [(StructSchema.field?_mem hf).2] at hfl
  unfold readNatField? readField?
  rw [show CTy.structTy "internal_state" = internalStateSchema.ty from rfl, hfl]
  simp only [bind, Option.bind, i64_ofInt_zero_add_bl, hfty]
  have : Sem.readVal tags m b (Int64.ofNat fd.off) (.typedef nm (.int .u32)) =
      some (.int .u32 (BitVec.ofNat 32 n)) := by simpa [Sem.readVal, CTy.unqual] using hrv
  rw [this]
  simp [IntKind.signed]

/-- `match_available` read at offset 168 as a field. -/
theorem dbG3_ma_field {tags : TypeEnv} {m : Mem} {b : BlockId} {v : BitVec 32}
    (hok : StructLayoutOK tags internalStateSchema)
    (hrd : Sem.readVal tags m b (Int64.ofNat 168) (.int .i32) = some (.int .i32 v)) :
    readField? tags m (.ptr b 0) "internal_state" "match_available" = some (.int .i32 v) := by
  have hf : internalStateSchema.field? "match_available" = some ⟨"match_available", 168, .int .i32, 4, 4⟩ := by
    deflate_schema_field_tac
  have hfl := hok.fieldLayoutSome _ (StructSchema.field?_mem hf).1
  rw [(StructSchema.field?_mem hf).2] at hfl
  unfold readField?
  rw [show CTy.structTy "internal_state" = internalStateSchema.ty from rfl, hfl]
  simp only [bind, Option.bind, i64_ofInt_zero_add_bl]
  exact hrd

theorem dbM1_ma_readVal {tags : TypeEnv} {m : Mem} {b : BlockId} {v : BitVec 32}
    (hok : StructLayoutOK tags internalStateSchema)
    (h : readField? tags m (.ptr b 0) "internal_state" "match_available" = some (.int .i32 v)) :
    Sem.readVal tags m b (Int64.ofNat 168) (.int .i32) = some (.int .i32 v) := by
  have hf : internalStateSchema.field? "match_available" = some ⟨"match_available", 168, .int .i32, 4, 4⟩ := by
    deflate_schema_field_tac
  have hfl := hok.fieldLayoutSome _ (StructSchema.field?_mem hf).1
  rw [(StructSchema.field?_mem hf).2] at hfl
  unfold readField? at h
  rw [show CTy.structTy "internal_state" = internalStateSchema.ty from rfl, hfl] at h
  simp only [bind, Option.bind, i64_ofInt_zero_add_bl] at h
  exact h

theorem dbM1_ri32 {tags : TypeEnv} {m m' : Mem} {b : BlockId} {P : Nat → Prop} {off : Nat}
    (h : BlkMut m m' b P) (hs : ∃ s, m.blocks b = some s) (hoff : off < 2 ^ 63)
    (hd : ∀ j, j < 4 → ¬ P (off + j)) :
    Sem.readVal tags m' b (Int64.ofNat off) (.int .i32) = Sem.readVal tags m b (Int64.ofNat off) (.int .i32) := by
  obtain ⟨s, hs⟩ := hs
  exact h.readVal_nat_unchanged hs hoff (fun j hj => hd j (by
    have e : sizeofTy tags (.int .i32) = 4 := by simp [IntKind.bytes]
    omega))

theorem dbG3_ru32 {tags : TypeEnv} {m m' : Mem} {b : BlockId} {P : Nat → Prop} {off : Nat}
    (h : BlkMut m m' b P) (hs : ∃ s, m.blocks b = some s) (hoff : off < 2 ^ 63)
    (hd : ∀ j, j < 4 → ¬ P (off + j)) :
    Sem.readVal tags m' b (Int64.ofNat off) (.int .u32) = Sem.readVal tags m b (Int64.ofNat off) (.int .u32) := by
  obtain ⟨s, hs⟩ := hs
  exact h.readVal_nat_unchanged hs hoff (fun j hj => hd j (by
    have e : sizeofTy tags (.int .u32) = 4 := by simp [IntKind.bytes]
    omega))

private theorem dbG3_insh_disj :
    internalStateSchema.fields.all (fun f => decide (f.name ≠ "ins_h") || decide (f.off + f.sz ≤ 160)) = true := by
  decide

theorem dbG3_untouched37 {fld : String} (hnf : fld ∉ dbG3_L8 ∨ fld = "ins_h") :
    ∀ fd ∈ internalStateSchema.fields, fd.name = fld → ∀ j < fd.sz, ¬ (160 ≤ fd.off + j ∧ fd.off + j < 188) := by
  intro fd hmem hname j hj hmod
  rcases hnf with hnf | hnf
  · exact dbG3_untouched hnf fd hmem hname j hj (Or.inr hmod)
  · have := List.all_eq_true.mp dbG3_insh_disj fd hmem
    simp only [Bool.or_eq_true, decide_eq_true_eq] at this
    rcases this with h | h
    · exact h (hname.trans hnf)
    · omega

/-- The optional `INSERT_STRING` of the slow body (`m → m3`), as needed by the else arm. -/
theorem dbG3_stage {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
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
    FastInsFrame m m3 dw ∧
    (∀ hblk, m.blocks dw.headBid = some hblk → ∃ hblk', m3.blocks dw.headBid = some hblk' ∧ BlockMetaEq hblk hblk') ∧
    (∀ pblk, m.blocks dw.prevBid = some pblk → ∃ pblk', m3.blocks dw.prevBid = some pblk' ∧ BlockMetaEq pblk pblk') ∧
    NonPtrBytes m3 dw.prevBid (2 * ws) ∧
    (∃ ih', readNatField? prog.tags m3 (.ptr dw.stBid 0) "internal_state" "ins_h" = some ih' ∧ ih' < hs) ∧
    dbD4_HG prog.tags m3 dw.headBid dw.prevBid hs ws (ss + 1) ∧
    (∀ i < hs, ∃ x : BitVec 16,
      Sem.readVal prog.tags m3 dw.headBid (Int64.ofNat (2 * i)) (.int .u16) = some (.int .u16 x) ∧
      (x.toNat = 0 ∨ x.toNat + ins < ss + 1) ∧ (x.toNat = 0 ∨ x.toNat + 3 ≤ ss + look)) ∧
    LibGlobalsOk prog gEnv m0 os0 m3 os ∧
    LocalEffect m m3 os os [] (fun b => b = dw.stBid ∨ b = dw.pbufBid ∨ b = dw.headBid ∨ b = dw.prevBid)
      (fun _ => False) (fun _ => False) := by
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
    have hE := (BlkMut.refl m3 dw.stBid).to_localEffect (os := os) hsb0
    refine ⟨⟨fun _ _ _ _ => rfl, fun s0 hs0 => ⟨s0, hs0, BlockMetaEq.refl s0, fun _ _ => rfl⟩⟩,
      fun hb hh => ⟨hb, hh, BlockMetaEq.refl _⟩, fun pb hp => ⟨pb, hp, BlockMetaEq.refl _⟩, hpnp,
      ⟨ihS, f1, g7⟩, ⟨validPrevChain_add 1 hvc hstr, fun i hi => ?_⟩, fun i hi => ?_, hlib,
      LocalEffect.trans_blocks_noAlloc hE hE (fun _ hb => Or.inl hb) (fun _ hb => Or.inl hb)⟩
    · obtain ⟨y, hy, hc⟩ := hh1 (Or.inl (by omega)) i hi
      obtain ⟨y', hy', hlt⟩ := hrdS i hi
      rw [hy] at hy'
      have := dbD4_u16_inj hy'
      subst this
      exact ⟨y, hy, by omega, hlt⟩
    · obtain ⟨y, hy, hc⟩ := hh1 (Or.inl (by omega)) i hi
      obtain ⟨y', hy', hb⟩ := hFHB ssS lkS hsS hss hlk hhs i hi
      rw [hy] at hy'
      have := dbD4_u16_inj hy'
      subst this
      exact ⟨y, hy, by omega, hb⟩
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
    have hg3 := dbD4_hg_insert hg0 hWlt (by omega) hss16 (by omega) hold hrdH
      (fun i hi hne => by rw [hothH i hne (by omega), readVal_eq_of_blocks_eq prog.tags (hhd21.trans hhd10)])
      (by rw [readVal_eq_of_blocks_eq prog.tags hpv32, ← hImod]; exact hrdP)
      (fun j hj hjne => by
        rw [readVal_eq_of_blocks_eq prog.tags hpv32, hothP j (by rw [hImod]; exact hjne) (by omega),
          readVal_eq_of_blocks_eq prog.tags hpv10])
    have h1np : NonPtrBytes m1 dw.prevBid (2 * wsize) := hpnp.congr_block hpv10
    have h2np : NonPtrBytes m2 dw.prevBid (2 * wsize) :=
      fw_nonPtr_mut (by rw [hpv10]; exact hpb)
        (by rw [hImod]; have := Nat.mod_lt ssS (show 0 < wsize by omega); omega)
        hmmP ⟨_, hrdP⟩ h1np
    have hlib1 := hbm.libGlobalsOk hsb0 hk0 hlib
    have hlib2 := (dbB1_mmr_blkMut hmmP).libGlobalsOk (by rw [hpv10]; exact hpb) hpkR hlib1
    have hlib3 := (dbB1_mmr_blkMut hmmH).libGlobalsOk (by rw [hhd21, hhd10]; exact hhb) k1 hlib2
    have e1 := hbm.to_localEffect (os := os) hsb0
    have e2 := (dbB1_mmr_blkMut hmmP).to_localEffect (os := os) (by rw [hpv10]; exact hpb)
    have e3 := (dbB1_mmr_blkMut hmmH).to_localEffect (os := os) (by rw [hhd21, hhd10]; exact hhb)
    have e12 := LocalEffect.trans_blocks_noAlloc e1 e2
      (S := fun b => b = dw.stBid ∨ b = dw.pbufBid ∨ b = dw.headBid ∨ b = dw.prevBid)
      (fun _ hb => Or.inl hb) (fun _ hb => Or.inr (Or.inr (Or.inr hb)))
    refine ⟨hfr, fun hblk' hh' => ?_, fun pblk' hp' => ?_, h2np.congr_block hpv32, ⟨W.toNat, hih3, hWlt⟩, hg3,
      fun i hi => ?_, hlib3,
      LocalEffect.trans_blocks_noAlloc e12 e3 (fun _ hb => hb) (fun _ hb => Or.inr (Or.inr (Or.inl hb)))⟩
    · rw [← hhd10, ← hhd21] at hh'
      obtain ⟨b', hb', hme, _⟩ := hmmH.2.2 _ hh'
      exact ⟨b', hb', hme⟩
    · rw [← hpv10] at hp'
      obtain ⟨b', hb', hme, _⟩ := hmmP.2.2 _ hp'
      exact ⟨b', by rw [hpv32]; exact hb', hme⟩
    · by_cases hii : i = W.toNat
      · subst hii
        have hsn : (BitVec.ofNat 16 ssS).toNat = ssS := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hss16]
        exact ⟨_, hrdH, Or.inr (by rw [hsn]; omega), Or.inr (by rw [hsn]; omega)⟩
      · obtain ⟨y, hy, hb⟩ := hFHB ssS lkS hsS hss hlk hhs i hi
        obtain ⟨y', hy', hc', _⟩ := hg0.2 i hi
        rw [hy] at hy'
        have := dbD4_u16_inj hy'
        subst this
        refine ⟨y, ?_, by omega, hb⟩
        rw [hothH i hii (by omega), readVal_eq_of_blocks_eq prog.tags (hhd21.trans hhd10)]
        exact hy

/-- Named premise for the else arm: facts its chain (`dbG2_SlowElseChainW`) does not record. The
`longest_match` post (`match_length ≤ 258`, the match distance `1 ≤ strstart - match_start ≤ MAX_DIST` for
a usable match) and `prev_length ≤ 258`; `deflate_slow` is entered only for `level ≥ 4` and
`strategy ∉ {Z_HUFFMAN_ONLY, Z_RLE}` (not in `dbN1_LevelPosPreOld`); and one unit of slack in the at-rest
bound I2 (`strstart - block_start + 86 (sym_end - sym_next) ≤ 2^30`) for the pending literal of the arm. -/
def dbG3_ElseFacts (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) : Prop :=
  ∀ (s0 : SymState) (n : Nat) (r r' : RegEnv) (m m6 : Mem) (os : OSState) (stBid : BlockId) (look ss : Nat)
    (hv : Nat) (m3 m5 : Mem) (pl pm ml6 ms6 : Nat),
    s0.regs.lookup "s" = some (.ptr stBid 0, huffSPtrTy) →
    dbG2_SlowElsePre2W prog gEnv m0 os0 s0 n r r' m m6 os stBid look ss →
    SlowInsRel prog m stBid look ss hv m3 →
    BlkMut m3 m5 stBid (fun i => (160 ≤ i ∧ i < 168) ∨ (184 ≤ i ∧ i < 188)) →
    Sem.readVal prog.tags m5 stBid (Int64.ofNat 184) (.int .u32) = some (.int .u32 (BitVec.ofNat 32 pl)) →
    Sem.readVal prog.tags m5 stBid (Int64.ofNat 164) (.int .u32) = some (.int .u32 (BitVec.ofNat 32 pm)) →
    BlkMut m5 m6 stBid (fun i => (160 ≤ i ∧ i < 164) ∨ (176 ≤ i ∧ i < 180)) →
    Sem.readVal prog.tags m6 stBid (Int64.ofNat 160) (.int .u32) = some (.int .u32 (BitVec.ofNat 32 ml6)) →
    Sem.readVal prog.tags m6 stBid (Int64.ofNat 176) (.int .u32) = some (.int .u32 (BitVec.ofNat 32 ms6)) →
    (∀ lvl stg, readIntField? prog.tags m (.ptr stBid 0) "internal_state" "level" = some lvl →
      readIntField? prog.tags m (.ptr stBid 0) "internal_state" "strategy" = some stg →
      4 ≤ lvl ∧ stg ≠ 2 ∧ stg ≠ 3) ∧
    (∀ bs sn se, readIntField? prog.tags m (.ptr stBid 0) "internal_state" "block_start" = some bs →
      readNatField? prog.tags m (.ptr stBid 0) "internal_state" "sym_next" = some sn →
      readNatField? prog.tags m (.ptr stBid 0) "internal_state" "sym_end" = some se →
      ∀ ma, readIntField? prog.tags m (.ptr stBid 0) "internal_state" "match_available" = some ma →
      (ss : Int) - bs - ma + 86 * ((se : Int) - sn) ≤ 1073741824)

/-- (A2) Narrowed: the else arm runs only when the previous match is not taken, i.e.
`prev_length ≥ MIN_MATCH → match_length > prev_length` (the `if` condition of the previous-match arm,
not recorded by `dbG2_SlowElsePre2W`). Needed for RestSlack I9 at the else-arm exit. -/
def dbA2_ElseBranch (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) : Prop :=
  ∀ (s0 : SymState) (n : Nat) (r r' : RegEnv) (m m6 : Mem) (os : OSState) (stBid : BlockId) (look ss : Nat)
    (hv : Nat) (m3 m5 : Mem) (pl pm ml6 ms6 : Nat),
    dbG2_SlowElsePre2W prog gEnv m0 os0 s0 n r r' m m6 os stBid look ss →
    SlowInsRel prog m stBid look ss hv m3 →
    BlkMut m3 m5 stBid (fun i => (160 ≤ i ∧ i < 168) ∨ (184 ≤ i ∧ i < 188)) →
    Sem.readVal prog.tags m5 stBid (Int64.ofNat 184) (.int .u32) = some (.int .u32 (BitVec.ofNat 32 pl)) →
    Sem.readVal prog.tags m5 stBid (Int64.ofNat 164) (.int .u32) = some (.int .u32 (BitVec.ofNat 32 pm)) →
    BlkMut m5 m6 stBid (fun i => (160 ≤ i ∧ i < 164) ∨ (176 ≤ i ∧ i < 180)) →
    Sem.readVal prog.tags m6 stBid (Int64.ofNat 160) (.int .u32) = some (.int .u32 (BitVec.ofNat 32 ml6)) →
    Sem.readVal prog.tags m6 stBid (Int64.ofNat 176) (.int .u32) = some (.int .u32 (BitVec.ofNat 32 ms6)) →
    3 ≤ pl → pl < ml6

/-- (A2) The two narrowed `deflate_slow` facts introduced by the Phase-1 RestSlack clauses I8/I9. -/
def dbA2_SlowNarrow (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) : Prop :=
  dbA2_SlowBreakPl prog gEnv m0 os0 ∧ dbA2_SlowEntryI2 prog gEnv m0 os0

theorem dbG3_elseMemW_holds {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (hF : dbG3_ElseFacts prog gEnv m0 os0) :
    dbG2_SlowElseMemOblW prog gEnv m0 os0 := by
  intro s0 n r r' m m6 m7 os stBid flush look ss hl1 hl2 hpre hbm67 r168 r172 r180
  have hok := internalStateLayoutOK_of_init h
  have hcs := internalStateSchemaComplete_of_init h
  have hpre0 := hpre
  obtain ⟨⟨hmid, hlk, hss, _, _, _, _, _, _, hlk1, hlk32⟩, _, _,
    ⟨hv, m3, m5, pl, pm, ml6, ms6, hins, hbm35, r184, r164, hbm56, r160, r176, hml6, hpl, hml258, hdist, hbr,
      hma6⟩⟩ := hpre
  obtain ⟨hlvl4f, hI2⟩ := hF s0 n r r' m m6 os stBid look ss hv m3 m5 pl pm ml6 ms6
    hl1 hpre0 hins hbm35 r184 r164 hbm56 r160 r176
  have hEB9 : 3 ≤ pl → pl < ml6 := hbr
  obtain ⟨_, _, _, _, stB, flB, hl1', hl2', hspre, _, _, _, _, _, hlazy⟩ := hmid
  rw [hl1] at hl1'; rw [hl2] at hl2'
  simp only [Option.some.injEq, Prod.mk.injEq, Val.ptr.injEq, Val.int.injEq, heq_eq_eq, true_and,
    and_true] at hl1' hl2'
  subst hl1' hl2'
  dsimp only at hspre hlazy
  have hspre0 := hspre
  rcases hspre with ⟨⟨⟨hlibm, sPtr, flp, strmPtr, sb, soff, dw, nI, nO, aI, aO, hargs, hsp, hstrmp, _, _,
      _, hinv, _, _, _, _, _, _, hsb, _, _, _, _, _, _, _, _, _, _, _⟩, sP2, fl2, lvl, hargs2, hlvl, hlvl0⟩,
      stB3, fl3, hargs3, hx, hM22⟩
  subst hsp hstrmp
  have hst : stBid = dw.stBid := by
    simp only [List.cons.injEq, Val.ptr.injEq, and_true] at hargs; exact hargs.1
  subst hst
  have e3 := (List.cons.inj hargs3).1
  injection e3 with e3a _
  subst e3a
  obtain ⟨rfl, -⟩ := List.cons.inj hargs2
  -- facts at `m`
  rcases hinv.1.2.2.2.2.2.2.2.2.2.2.2.2.1 with ⟨wbits, wsize, wmask, winSize, _, rws, _, _, _, wb2, wb3, _, wb5,
    _, _, _, _, _, _, hhash, hpos⟩
  obtain ⟨ihS, hbits, hsS, hmS, hshS, hblkS, f1, f2, f3, f4, f5, g1, g2, g3, g4, g5, g6, g7, f6', hmbS, k1, k2, k3,
    k4, k5, hrdS⟩ := hhash
  obtain ⟨bsS, mlS, pmS, maS, ssS, msS, lkS, plS, _, _, _, _, insS, _, hwS, wblk,
    q1, q2, q3, q4, q5, q6, q7, q8, _, _, _, _, q13, _, q15, c1, c2, c3, c4, c5, c6, c7, _⟩ := hpos
  have e5 : ssS = ss := Option.some.inj (q5.symm.trans hss)
  have e7 : lkS = look := Option.some.inj (q7.symm.trans hlk)
  subst e5 e7
  rcases hinv.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1 with ⟨lbS, _, _, _, snS, seS, _, _, _, _, _, _, pblkS,
      rlb, _, _, _, _, _, r7, r8, _⟩
  have hroom : snS + 3 ≤ seS := hx.2.1 snS seS r7 r8
  rcases hinv.1.2.2.2.2.2.2.2.2.2.2.2.1 with ⟨_, _, lastFlushS, levelS, strategyS, _, _, _, r3l, r5l, _, _, r6l, _, _⟩
  have elv : levelS = lvl := Option.some.inj (r5l.symm.trans hlvl)
  subst elv
  have hlvl4 := hlvl4f levelS strategyS hlvl r6l
  obtain ⟨mtS, rmt⟩ : ∃ mt, readNatField? prog.tags m (.ptr dw.stBid 0) "internal_state" "matches" = some mt := by
    rcases hinv.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1 with ⟨_, _, _, _, _, _, _, _, mt, _, _, _, _, _, _, _, _, _, _, _, _,
      _, _, rmt, _⟩
    exact ⟨mt, rmt⟩
  obtain ⟨sblk0, hsb0, hk0, hrw0, hsz0, hal0⟩ := hinv.1.2.1
  have hnd := hinv.1.1
  simp only [DeflateWitness.ownedList, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
    not_or] at hnd
  have hsb' := hsb
  simp only [DeflateWitness.ownedList, List.mem_cons, List.not_mem_nil, or_false, not_or] at hsb'
  have hne_sp : dw.stBid ≠ dw.prevBid := hnd.1.2.1
  have hne_sh : dw.stBid ≠ dw.headBid := hnd.1.2.2.1
  have hne_spb := DeflateStateInvCore.stBid_ne_pbufBid hinv.1
  have hpwb : 2 ^ wbits ≤ 2 ^ 15 := Nat.pow_le_pow_right (by decide) wb2
  have hss16 : ssS + 1 ≤ 65536 := by omega
  obtain ⟨_, hFHB0⟩ := hlazy sb soff dw rfl hinv
  -- the optional insert
  obtain ⟨hfr, hhdM, hprvM, hnp3, ⟨ih3, hih3, hih3lt⟩, hg3, hhd3, hlib3, hle3⟩ :=
    dbG3_stage h hinv hlibm hlvl hlvl0 rmt f3 rws q5 q7 hlk1 q13 hFHB0 hins
  obtain ⟨s3, hs3, hme3, _⟩ := hfr.2 sblk0 hsb0
  obtain ⟨s5, hs5, hme5, _⟩ := hbm35.blkRel s3 hs3
  obtain ⟨s6, hs6, hme6, _⟩ := hbm56.blkRel s5 hs5
  have hma0m : readIntField? prog.tags m (.ptr dw.stBid 0) "internal_state" "match_available" = some 0 := by
    have hbm36 : BlkMut m3 m6 dw.stBid (fun i => (160 ≤ i ∧ i < 168) ∨ (176 ≤ i ∧ i < 188)) :=
      (hbm35.trans hbm56).mono (fun i hi => by omega)
    have e1 := dbM1_ri32 (tags := prog.tags) (off := 168) hbm36 ⟨_, hs3⟩ (by decide) (fun j hj hP => by omega)
    have e2 : Sem.readVal prog.tags m3 dw.stBid (Int64.ofNat 168) (.int .i32) =
        Sem.readVal prog.tags m dw.stBid (Int64.ofNat 168) (.int .i32) :=
      hfr.readVal_st hsb0 (by decide) (fun j _ hP => by omega)
    have r := (e1.trans e2).symm.trans (dbM1_ma_readVal hok hma6)
    unfold readIntField?
    rw [dbG3_ma_field hok r]
    rfl
  obtain ⟨s7, hs7, hme7, _⟩ := hbm67.blkRel s6 hs6
  have hm07 : BlockMetaEq sblk0 s7 := ((hme3.trans hme5).trans hme6).trans hme7
  have hbm37 : BlkMut m3 m7 dw.stBid (fun i => 160 ≤ i ∧ i < 188) :=
    ((hbm35.trans hbm56).trans hbm67).mono (fun i hi => by omega)
  have hrf7 : ∀ fld, fld ∉ dbG3_L8 →
      readField? prog.tags m7 (.ptr dw.stBid 0) "internal_state" fld =
        readField? prog.tags m (.ptr dw.stBid 0) "internal_state" fld :=
    fun fld hf => (hbm37.readField?_unchanged hok hcs hs3 (dbG3_untouched37 (Or.inl hf))).trans
      (hfr.readField?_st hok hcs hsb0 (fif_field_untouched (fun e => hf (by rw [e]; decide))))
  have hrv7 : ∀ (off : Nat) (ty : CTy), 188 ≤ off → off < 2 ^ 63 →
      Sem.readVal prog.tags m7 dw.stBid (Int64.ofNat off) ty = Sem.readVal prog.tags m dw.stBid (Int64.ofNat off) ty :=
    fun off ty h1 h2 => (hbm37.readVal_nat_unchanged hs3 h2 (fun j _ hP => by omega)).trans
      (hfr.readVal_st hsb0 h2 (fun j _ hP => by omega))
  have r160' : Sem.readVal prog.tags m7 dw.stBid (Int64.ofNat 160) (.int .u32) =
      some (.int .u32 (BitVec.ofNat 32 ml6)) :=
    (dbG3_ru32 hbm67 ⟨_, hs6⟩ (by decide) (fun j hj hP => by omega)).trans r160
  have r176' : Sem.readVal prog.tags m7 dw.stBid (Int64.ofNat 176) (.int .u32) =
      some (.int .u32 (BitVec.ofNat 32 ms6)) :=
    (dbG3_ru32 hbm67 ⟨_, hs6⟩ (by decide) (fun j hj hP => by omega)).trans r176
  have r164' : Sem.readVal prog.tags m7 dw.stBid (Int64.ofNat 164) (.int .u32) =
      some (.int .u32 (BitVec.ofNat 32 pm)) :=
    (dbG3_ru32 hbm67 ⟨_, hs6⟩ (by decide) (fun j hj hP => by omega)).trans
      ((dbG3_ru32 hbm56 ⟨_, hs5⟩ (by decide) (fun j hj hP => by omega)).trans r164)
  have r184' : Sem.readVal prog.tags m7 dw.stBid (Int64.ofNat 184) (.int .u32) =
      some (.int .u32 (BitVec.ofNat 32 pl)) :=
    (dbG3_ru32 hbm67 ⟨_, hs6⟩ (by decide) (fun j hj hP => by omega)).trans
      ((dbG3_ru32 hbm56 ⟨_, hs5⟩ (by decide) (fun j hj hP => by omega)).trans r184)
  have hml7 : readNatField? prog.tags m7 (.ptr dw.stBid 0) "internal_state" "match_length" = some ml6 := by
    have := dbG3_nat_u32 hok (fld := "match_length") (fd := ⟨"match_length", 160, .typedef "uInt" (.int .u32), 4, 4⟩)
      rfl rfl r160'
    rwa [Nat.mod_eq_of_lt (by omega)] at this
  have hpl7 : readNatField? prog.tags m7 (.ptr dw.stBid 0) "internal_state" "prev_length" = some pl := by
    have := dbG3_nat_u32 hok (fld := "prev_length") (fd := ⟨"prev_length", 184, .typedef "uInt" (.int .u32), 4, 4⟩)
      rfl rfl r184'
    rwa [Nat.mod_eq_of_lt (by omega)] at this
  have hms7 := dbG3_nat_u32 hok (fld := "match_start") (fd := ⟨"match_start", 176, .typedef "uInt" (.int .u32), 4, 4⟩)
    rfl rfl r176'
  have hpm7 := dbG3_nat_u32 hok (fld := "prev_match") (fd := ⟨"prev_match", 164, .typedef "IPos" (.int .u32), 4, 4⟩)
    rfl rfl r164'
  have hlk7 : readNatField? prog.tags m7 (.ptr dw.stBid 0) "internal_state" "lookahead" = some (lkS - 1) := by
    have := dbG3_nat_u32 hok (fld := "lookahead") (fd := ⟨"lookahead", 180, .typedef "uInt" (.int .u32), 4, 4⟩)
      rfl rfl r180
    rwa [Nat.mod_eq_of_lt (by omega)] at this
  have hss7 : readNatField? prog.tags m7 (.ptr dw.stBid 0) "internal_state" "strstart" = some (ssS + 1) := by
    have := dbG3_nat_u32 hok (fld := "strstart") (fd := ⟨"strstart", 172, .typedef "uInt" (.int .u32), 4, 4⟩)
      rfl rfl r172
    rwa [Nat.mod_eq_of_lt (by omega)] at this
  have hma7 : readIntField? prog.tags m7 (.ptr dw.stBid 0) "internal_state" "match_available" = some 1 := by
    unfold readIntField?
    rw [dbG3_ma_field hok r168]
    rfl
  have hih7 : readNatField? prog.tags m7 (.ptr dw.stBid 0) "internal_state" "ins_h" = some ih3 := by
    have e : readNatField? prog.tags m7 (.ptr dw.stBid 0) "internal_state" "ins_h" =
        readNatField? prog.tags m3 (.ptr dw.stBid 0) "internal_state" "ins_h" := by
      unfold readNatField?
      rw [hbm37.readField?_unchanged hok hcs hs3 (dbG3_untouched37 (Or.inr rfl))]
    exact e.trans hih3
  have hbvms : BitVec.ofNat 32 (ms6 % 2 ^ 32) = BitVec.ofNat 32 ms6 :=
    BitVec.eq_of_toNat_eq (by simp [BitVec.toNat_ofNat])
  have hsb7 : m7.blocks sb = m.blocks sb :=
    (hbm37.otherEq sb hsb'.1).trans (hfr.1 sb hsb'.1 hsb'.2.2.2.1 hsb'.2.2.1)
  have hwin7 : m7.blocks dw.winBid = m.blocks dw.winBid :=
    (hbm37.otherEq _ (Ne.symm hnd.1.1)).trans (hfr.1 _ (Ne.symm hnd.1.1) hnd.2.1.2.1 hnd.2.1.1)
  have hpb7 : m7.blocks dw.pbufBid = m.blocks dw.pbufBid :=
    (hbm37.otherEq _ (Ne.symm hne_spb)).trans
      (hfr.1 _ (Ne.symm hne_spb) (Ne.symm hnd.2.2.2.1) (Ne.symm hnd.2.2.1.2))
  have hhd73 : m7.blocks dw.headBid = m3.blocks dw.headBid := hbm37.otherEq _ (Ne.symm hne_sh)
  have hpv73 : m7.blocks dw.prevBid = m3.blocks dw.prevBid := hbm37.otherEq _ (Ne.symm hne_sp)
  have hst7 : HeapRwBlock m7 dw.stBid 5968 8 :=
    ⟨s7, hs7, hm07.2.2.2.1.trans hk0, hm07.2.2.1.trans hrw0, by rw [hm07.1]; exact hsz0,
      by rw [hm07.2.1]; exact hal0⟩
  have hcore7 : DeflateStateInvCore prog.tags gEnv m7 (.ptr sb soff) dw := by
    refine dbG3_core (lvl := levelS) hinv.1 hsb7 hwin7 hpb7
      (fun pblk hp => by obtain ⟨b', hb', hme⟩ := hprvM pblk hp; exact ⟨b', by rw [hpv73]; exact hb', hme⟩)
      (fun hblk hh => by obtain ⟨b', hb', hme⟩ := hhdM hblk hh; exact ⟨b', by rw [hhd73]; exact hb', hme⟩)
      (fun ws hws => by
        have e := Option.some.inj (rws.symm.trans hws); subst e; exact hnp3.congr_block hpv73)
      hst7 hrf7 hrv7 hml7 hml258 hms7 hpl7 hpl hpm7 hma7 q7 hlk1 hlk7 q5 hss7
      (fun bks hb => by have := hI2 bks snS seS hb r7 r8 0 hma0m; omega)
      (fun ws hws h3 => by rw [hbvms]; exact hdist h3 ws hws) hlvl hlvl0
      (fun hs' h' => by have e := Option.some.inj (f3.symm.trans h'); subst e; exact hih3lt) hih7
      (fun hs' ws' h1 h2 => by
        have e1 := Option.some.inj (f3.symm.trans h1); have e2 := Option.some.inj (rws.symm.trans h2)
        subst e1 e2
        have hg7 := hg3.congr hhd73 hpv73
        exact ⟨hg7.1, fun i hi => let ⟨x, hx', _, h2'⟩ := hg7.2 i hi; ⟨x, hx', h2'⟩⟩)
  have hrest7 : DeflateStateRestExtra prog.tags m7 dw :=
    dbG3_rest hinv.2 hrf7 q2 q4 hml7 hml6 hma7 q7 hlk1 hlk7 q5 hss7 q13
      (fun bks hb => by have e := Option.some.inj (q1.symm.trans hb); subst e; omega)
      hlvl hlvl4.1 r6l ⟨hlvl4.2.1, hlvl4.2.2⟩ hx.1
      (fun hs' h' i hi => by
        have e := Option.some.inj (f3.symm.trans h'); subst e
        obtain ⟨x, hx', h1, _⟩ := hhd3 i hi
        exact ⟨x, by rw [readVal_eq_of_blocks_eq prog.tags hhd73]; exact hx', h1⟩)
      (fun hs' h' i hi => by
        have e := Option.some.inj (f3.symm.trans h'); subst e
        obtain ⟨x, hx', _, h2⟩ := hhd3 i hi
        exact ⟨x, by rw [readVal_eq_of_blocks_eq prog.tags hhd73]; exact hx', h2⟩)
  have hinv7 : DeflateStateInv prog.tags gEnv m7 (.ptr sb soff) dw := ⟨hcore7, hrest7⟩
  have hle7 : LocalEffect m m7 os os [] (fun b => b = dw.stBid ∨ b = dw.pbufBid ∨ b = dw.headBid ∨ b = dw.prevBid)
      (fun _ => False) (fun _ => False) :=
    LocalEffect.trans_blocks_noAlloc hle3 (hbm37.to_localEffect (os := os) hs3) (fun _ hb => hb) (fun _ hb => Or.inl hb)
  have hlib7 : LibGlobalsOk prog gEnv m0 os0 m7 os := hbm37.libGlobalsOk hs3 (hme3.2.2.2.1.trans hk0) hlib3
  obtain ⟨hstep, hpre7⟩ := dbG3_step_pre2 hspre0 hlib7
    (fun sb' soff' dw' hst' hinv' => by
      have := deflateWitness_eq_of_inv hinv hinv' hst'.symm; subst this
      exact hle7)
    (fun sb' soff' dw' hst' hinv' => by
      have := deflateWitness_eq_of_inv hinv hinv' hst'.symm; subst this
      have es := hinv.1.2.2.2.2.2.2.2.1.symm.trans hinv'.1.2.2.2.2.2.2.2.1
      simp only [Option.some.injEq, Val.ptr.injEq] at es
      obtain ⟨rfl, rfl⟩ := es
      exact hinv7)
    hrf7 q7 hlk7 q5 hss7 (dbG3_nat_of_int q4 (by omega)) (dbG3_nat_of_int hma7 (by decide)) hlk1
    (fun bs sn se h1 h2 h3 => by have := hI2 bs sn se h1 h2 h3 0 hma0m; omega) hma7
    (fun pl' hpl' h3 ml' hml' => by
      have e1 := Option.some.inj (hpl7.symm.trans hpl'); have e2 := Option.some.inj (hml7.symm.trans hml')
      subst e1 e2; exact hEB9 h3)
  refine ⟨hpre7, hstep, hlk7, fun sb' soff' hsr => ?_, fun sb' soff' dw' hst' hinv' => ?_⟩
  · have es := hinv.1.2.2.2.2.2.2.2.1.symm.trans hsr
    simp only [Option.some.injEq, Val.ptr.injEq] at es
    obtain ⟨rfl, rfl⟩ := es
    exact ⟨(hrf7 "strm" (by decide)).trans hsr, readNatField?_congr_block _ hsb7⟩
  · have := deflateWitness_eq_of_inv hinv7 hinv' hst'.symm; subst this
    refine ⟨slowLazyExtra_of_inv hinv', ?_⟩
    intro ss' lk' hs' h1 h2 h3 i hi
    rw [hss7] at h1; rw [hlk7] at h2
    have hhs7 : readNatField? prog.tags m7 (.ptr dw.stBid 0) "internal_state" "hash_size" =
        readNatField? prog.tags m (.ptr dw.stBid 0) "internal_state" "hash_size" := by
      unfold readNatField?; rw [hrf7 "hash_size" (by decide)]
    rw [hhs7, f3] at h3
    have e1 := Option.some.inj h1; have e2 := Option.some.inj h2; have e3 := Option.some.inj h3
    subst e1 e2 e3
    obtain ⟨x, hx', _, h2'⟩ := hhd3 i hi
    exact ⟨x, by rw [readVal_eq_of_blocks_eq prog.tags hhd73]; exact hx', by omega⟩

/-- `deflate_slow` meets its frozen spec, with the else-arm memory obligation discharged. -/
noncomputable def dbG3_deflateSlowSpec {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (insInv : SymState → Nat → SymState → Prop) (insMeas : SymState → Nat)
    (hH : SlowEntryHeadObl prog gEnv m0 os0) (hfw : FillWindowM11 prog gEnv m0 os0)
    (hLmEff : DeflateBlocks.dbM18_LmByteEffect prog gEnv m0 os0)
    (hPrev : dbP6_SlowPrevArmVCS prog gEnv m0 os0 userExt (fillWindowSpec2_closed h userExt)
      (trFlushBlockSpecF_closed0 h userExt) (flushPendingSpec h userExt) (longestMatchSpec2 h userExt)
      insInv insMeas)
    (hMa : dbP6_SlowMaArmVCS prog gEnv m0 os0 userExt (fillWindowSpec2_closed h userExt)
      (trFlushBlockSpecF_closed0 h userExt) (flushPendingSpec h userExt) (longestMatchSpec2 h userExt)
      insInv insMeas)
    (hF : dbG3_ElseFacts prog gEnv m0 os0)
    (hB : SlowBreakBflush prog gEnv m0 os0) (hA2 : dbA2_SlowNarrow prog gEnv m0 os0) :
    FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) deflateTU_fn_deflate_slow
      (dbTF_SlowPreOld prog gEnv m0 os0) (dbA1_FrozenBlockPostO prog gEnv m0 os0) :=
  dbG2_deflateSlowSpec2 h userExt insInv insMeas hH hfw hLmEff hPrev hMa (dbG3_elseMemW_holds h hF) hB hA2.1 hA2.2

end Zlib.Proof

import Zlib.Proof.Deflate.Blocks.Slow.S2E2
import Zlib.Proof.Deflate.InvLazyRestore

/-!
# `deflate_slow` lazy-literal arm: the relaxed invariant at the flush site (`Zlib.Proof.DeflateBlocksSlowS2E3`)

`dbS2_coreEmitMa` / `dbS2_restEmitMa` with the relaxed (Lazy) conclusions: the distance clause in its
relaxed disjunct (`matchStart < strstart ∧ strstart - 1 - matchStart ≤ w_size - 262`) and the head clause
with `≤`.
-/

namespace Zlib.Proof

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate
open Zlib.Proof.TreesCore Zlib.Proof.TreesBuild Zlib.Proof.TreesTallyDetect

set_option maxRecDepth 200000
set_option maxHeartbeats 4000000

theorem dbS2_coreEmitMaL {tags : TypeEnv} {gEnv : Env} {m1 m2 : Mem} {sb : BlockId} {soff : Int64}
    {dw : DeflateWitness} {look ss k sn se lc ml1 : Nat} {lvl : Int}
    (hc : DeflateStateInvCore tags gEnv m1 (.ptr sb soff) dw)
    (hsb : m2.blocks sb = m1.blocks sb)
    (hwin : m2.blocks dw.winBid = m1.blocks dw.winBid)
    (hprvB : ∀ pblk, m1.blocks dw.prevBid = some pblk → ∃ pblk', m2.blocks dw.prevBid = some pblk' ∧
      BlockMetaEq pblk pblk')
    (hhdB : ∀ hblk, m1.blocks dw.headBid = some hblk → ∃ hblk', m2.blocks dw.headBid = some hblk' ∧
      BlockMetaEq hblk hblk')
    (hpnp2 : ∀ ws, readNatField? tags m1 (.ptr dw.stBid 0) "internal_state" "w_size" = some ws →
      NonPtrBytes m2 dw.prevBid (2 * ws))
    (hst2 : HeapRwBlock m2 dw.stBid 5968 8)
    (hrf : ∀ fld, fld ∉ (dbS2_L10 : List String) →
      readField? tags m2 (.ptr dw.stBid 0) "internal_state" fld =
        readField? tags m1 (.ptr dw.stBid 0) "internal_state" fld)
    (_hml1 : readNatField? tags m1 (.ptr dw.stBid 0) "internal_state" "match_length" = some ml1)
    {ml2 : Nat} (hml2 : readNatField? tags m2 (.ptr dw.stBid 0) "internal_state" "match_length" = some ml2) (hml3 : ml2 ≤ 258)
    {ms2 : Nat} (hms2 : readNatField? tags m2 (.ptr dw.stBid 0) "internal_state" "match_start" = some ms2)
    {pm2 : Nat} (hpm2 : readNatField? tags m2 (.ptr dw.stBid 0) "internal_state" "prev_match" = some pm2)
    {pl2 : Nat} (hpl2 : readNatField? tags m2 (.ptr dw.stBid 0) "internal_state" "prev_length" = some pl2)
    (hpl258 : pl2 ≤ 258)
    (hc12 : ∀ ma ws, readIntField? tags m1 (.ptr dw.stBid 0) "internal_state" "match_available" = some ma →
      readNatField? tags m1 (.ptr dw.stBid 0) "internal_state" "w_size" = some ws → ma = 1 ∧ 3 ≤ ml2 →
      ms2 < ss + k ∧ ss + k - 1 - ms2 ≤ ws - 262)
    (hlk1 : readNatField? tags m1 (.ptr dw.stBid 0) "internal_state" "lookahead" = some look)
    (hlk2 : readNatField? tags m2 (.ptr dw.stBid 0) "internal_state" "lookahead" = some (look - k))
    (hss1 : readNatField? tags m1 (.ptr dw.stBid 0) "internal_state" "strstart" = some ss)
    (hss2 : readNatField? tags m2 (.ptr dw.stBid 0) "internal_state" "strstart" = some (ss + k))
    (hsn1 : readNatField? tags m1 (.ptr dw.stBid 0) "internal_state" "sym_next" = some sn)
    (hsn2 : readNatField? tags m2 (.ptr dw.stBid 0) "internal_state" "sym_next" = some (sn + 3))
    (hse : readNatField? tags m1 (.ptr dw.stBid 0) "internal_state" "sym_end" = some se)
    (hsn3 : sn + 3 ≤ se) (hk : k ≤ look)
    (hdiff : ∀ bks, readIntField? tags m1 (.ptr dw.stBid 0) "internal_state" "block_start" = some bks →
      ((ss + k : Nat) : Int) - bks ≤ 2 ^ 30)
    (hlvl : readIntField? tags m1 (.ptr dw.stBid 0) "internal_state" "level" = some lvl) (hlvl0 : 0 < lvl)
    (hpend0 : readNatField? tags m1 (.ptr dw.stBid 0) "internal_state" "pending" = some 0)
    (hpb2 : ∀ pblk, m1.blocks dw.pbufBid = some pblk → ∃ pblk', m2.blocks dw.pbufBid = some pblk' ∧
      pblk'.kind = pblk.kind ∧ pblk'.perm = pblk.perm ∧ pblk'.size = pblk.size ∧ pblk'.align = pblk.align ∧
      ∀ lb, readNatField? tags m1 (.ptr dw.stBid 0) "internal_state" "lit_bufsize" = some lb →
        ∀ j < sn + 3, ∃ u : UInt8, pblk'.bytes (lb + j) = .byte u)
    (hlc : lc < 573)
    (hrv : ∀ (off : Nat), 2748 ≤ off → off + 8 ≤ 5900 → ∀ (ty : CTy), sizeofTy tags ty ≤ 8 →
      Sem.readVal tags m2 dw.stBid (Int64.ofNat off) ty = Sem.readVal tags m1 dw.stBid (Int64.ofNat off) ty)
    (hrvt : ∀ i < 573, i ≠ lc →
      Sem.readVal tags m2 dw.stBid (Int64.ofNat (212 + 4 * i)) (.int .u16) =
        Sem.readVal tags m1 dw.stBid (Int64.ofNat (212 + 4 * i)) (.int .u16))
    (hrvd : ∀ i < 573,
      Sem.readVal tags m2 dw.stBid (Int64.ofNat (212 + 4 * i + 2)) (.int .u16) =
        Sem.readVal tags m1 dw.stBid (Int64.ofNat (212 + 4 * i + 2)) (.int .u16))
    (hfo : ∃ v : BitVec 16,
      Sem.readVal tags m2 dw.stBid (Int64.ofNat (212 + 4 * lc)) (.int .u16) = some (.int .u16 v))
    {dc : Nat} (hdc : dc < 61)
    (hrvtD : ∀ i < 61, i ≠ dc →
      Sem.readVal tags m2 dw.stBid (Int64.ofNat (2504 + 4 * i)) (.int .u16) =
        Sem.readVal tags m1 dw.stBid (Int64.ofNat (2504 + 4 * i)) (.int .u16))
    (hrvdD : ∀ i < 61,
      Sem.readVal tags m2 dw.stBid (Int64.ofNat (2504 + 4 * i + 2)) (.int .u16) =
        Sem.readVal tags m1 dw.stBid (Int64.ofNat (2504 + 4 * i + 2)) (.int .u16))
    (hfoD : ∃ v : BitVec 16,
      Sem.readVal tags m2 dw.stBid (Int64.ofNat (2504 + 4 * dc)) (.int .u16) = some (.int .u16 v))
    (hsym2 : DeflateSymTreeInv tags m2 dw)
    {ih' : Nat}
    (hhs : ∀ hs, readNatField? tags m1 (.ptr dw.stBid 0) "internal_state" "hash_size" = some hs → ih' < hs)
    (hih2 : readNatField? tags m2 (.ptr dw.stBid 0) "internal_state" "ins_h" = some ih')
    (hHG : ∀ hs ws, readNatField? tags m1 (.ptr dw.stBid 0) "internal_state" "hash_size" = some hs →
      readNatField? tags m1 (.ptr dw.stBid 0) "internal_state" "w_size" = some ws →
      dbD4_HG tags m2 dw.headBid dw.prevBid hs ws (ss + k)) :
    DeflateStateInvCoreLazy tags gEnv m2 (.ptr sb soff) dw := by
  have hn : ∀ fld, fld ∉ (dbS2_L10 : List String) →
      readNatField? tags m2 (.ptr dw.stBid 0) "internal_state" fld =
        readNatField? tags m1 (.ptr dw.stBid 0) "internal_state" fld :=
    fun fld hf => by unfold readNatField?; rw [hrf fld hf]
  have hi : ∀ fld, fld ∉ (dbS2_L10 : List String) →
      readIntField? tags m2 (.ptr dw.stBid 0) "internal_state" fld =
        readIntField? tags m1 (.ptr dw.stBid 0) "internal_state" fld :=
    fun fld hf => by unfold readIntField?; rw [hrf fld hf]
  have hzs : ∀ fld, readField? tags m2 (.ptr sb soff) "z_stream_s" fld =
      readField? tags m1 (.ptr sb soff) "z_stream_s" fld := fun _ => readField?_congr_block tags hsb
  have hR16 : ∀ off, 2748 ≤ off → off + 8 ≤ 5900 → Sem.readVal tags m2 dw.stBid (Int64.ofNat off) (.int .u16) =
      Sem.readVal tags m1 dw.stBid (Int64.ofNat off) (.int .u16) :=
    fun off h1 h2 => hrv off h1 h2 _ (by rw [sizeofTy_int]; decide)
  have hR8 : ∀ off, 2748 ≤ off → off + 8 ≤ 5900 → Sem.readVal tags m2 dw.stBid (Int64.ofNat off) (.int .u8) =
      Sem.readVal tags m1 dw.stBid (Int64.ofNat off) (.int .u8) :=
    fun off h1 h2 => hrv off h1 h2 _ (by rw [sizeofTy_int]; decide)
  have hRi : ∀ off, 2748 ≤ off → off + 8 ≤ 5900 → Sem.readVal tags m2 dw.stBid (Int64.ofNat off) (.int .i32) =
      Sem.readVal tags m1 dw.stBid (Int64.ofNat off) (.int .i32) :=
    fun off h1 h2 => hrv off h1 h2 _ (by rw [sizeofTy_int]; decide)
  have hRp : ∀ off t, 2748 ≤ off → off + 8 ≤ 5900 → Sem.readVal tags m2 dw.stBid (Int64.ofNat off) (.ptr t) =
      Sem.readVal tags m1 dw.stBid (Int64.ofNat off) (.ptr t) :=
    fun off t h1 h2 => hrv off h1 h2 _ (by rw [sizeofTy_ptr]; decide)
  rcases hc with ⟨hnd, _hhst, hs1, hs2, hs3, hop, had, hstrm_f, hstat, hwrap, hgz0, hsc,
    hw, hpbuf, hdesc, htr, hlt, hdt, hblt, hblc, hdep, _, _⟩
  refine ⟨hnd, hst2, (hzs _).trans hs1, (hzs _).trans hs2, (hzs _).trans hs3,
    by rw [hzs]; exact hop, by unfold readNatField? at had ⊢; rw [hzs]; exact had,
    (hrf "strm" (by decide)).trans hstrm_f,
    by rw [hi "status" (by decide)]; exact hstat,
    by rw [hi "wrap" (by decide), hi "status" (by decide)]; exact hwrap,
    by rw [hrf "gzhead" (by decide)]; exact hgz0,
    ?_, ?_, ?_, ?_, ?_, ?_,
    ?_,
    fun i hi' => by rw [hR16 _ (by omega) (by omega), hR16 _ (by omega) (by omega)]; exact hblt i hi',
    fun i hi' => by rw [hR16 _ (by omega) (by omega)]; exact hblc i hi',
    fun i hi' => by rw [hR8 _ (by omega) (by omega)]; exact hdep i hi',
    ?_, hsym2⟩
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
      obtain ⟨hv, hr, _, h2⟩ := (hHG hs ws f3 r2).2 i hi'
      exact ⟨hv, hr, h2⟩
    · rcases hpos with ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14, p15, wblk1,
        q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15,
        c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, hmwb1, hbytes1⟩
      have e5 : p5 = ss := Option.some.inj (q5.symm.trans hss1)
      have e7 : p7 = look := Option.some.inj (q7.symm.trans hlk1)
      subst e5 e7
      have hd := hdiff p1 q1
      exact ⟨p1, ml2, pm2, p4, p5 + k, ms2, p7 - k, pl2, p9, p10, p11, p12, p13, p14, p15, wblk1,
        (hi "block_start" (by decide)).trans q1, hml2,
        hpm2, (hi "match_available" (by decide)).trans q4,
        hss2, hms2, hlk2, hpl2,
        (hn "max_chain_length" (by decide)).trans q9, (hn "max_lazy_match" (by decide)).trans q10,
        (hn "good_match" (by decide)).trans q11, (hi "nice_match" (by decide)).trans q12,
        (hn "insert" (by decide)).trans q13, (hi "slid" (by decide)).trans q14,
        (hn "high_water" (by decide)).trans q15,
        by omega, by omega, c3, by omega, by omega, by push_cast at hd ⊢; omega, c7,
        fun h => by have := c8 h; omega, hpl258, hml3, c11,
        fun h => Or.inr (hc12 p4 ws q4 r2 h), hwin ▸ hmwb1, hbytes1⟩
  · rcases hpbuf with ⟨lb, pbs, poo, pend, sn0, se0, ol, sl, mt, bb, bv, bu, pblk,
      r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14,
      k1, k2, k3, k4, k5, k6, k7, k8, k9, k10, k11, k12, hmpb, pb2, pb3, pb4, pb5, _, _⟩
    have epd : pend = 0 := Option.some.inj (r5.symm.trans hpend0)
    have esn : sn0 = sn := Option.some.inj (r7.symm.trans hsn1)
    have ese : se0 = se := Option.some.inj (r8.symm.trans hse)
    subst epd esn ese
    obtain ⟨pblk', hpb', ek, ep, esz, eal, hby⟩ := hpb2 pblk hmpb
    exact ⟨lb, pbs, poo, 0, sn0 + 3, se0, ol, sl, mt, bb, bv, bu, pblk',
      (hn "lit_bufsize" (by decide)).trans r1, (hn "pending_buf_size" (by decide)).trans r2,
      (hrf "pending_buf" (by decide)).trans r3, (hrf "pending_out" (by decide)).trans r4,
      (hn "pending" (by decide)).trans r5, (hrf "sym_buf" (by decide)).trans r6,
      hsn2, (hn "sym_end" (by decide)).trans r8,
      (hn "opt_len" (by decide)).trans r9, (hn "static_len" (by decide)).trans r10,
      (hn "matches" (by decide)).trans r11, (hn "bi_buf" (by decide)).trans r12,
      (hi "bi_valid" (by decide)).trans r13, (hi "bi_used" (by decide)).trans r14,
      k1, k2, k3, k4, by omega, k6, k7, k8, k9, k10, k11, k12, hpb', ek.trans pb2, ep.trans pb3,
      by rw [esz]; exact pb4, by rw [eal]; exact pb5, fun j hj => absurd hj (by omega), hby lb r1⟩
  · rcases hdesc with ⟨b1, b2, b3, g1, g2, g3, d1, d2, d3, d4, d5, d6⟩
    exact ⟨b1, b2, b3, g1, g2, g3,
      (hRp 2904 _ (by omega) (by omega)).trans d1, (hRp 2920 _ (by omega) (by omega)).trans d2,
      (hRp 2928 _ (by omega) (by omega)).trans d3, (hRp 2944 _ (by omega) (by omega)).trans d4,
      (hRp 2952 _ (by omega) (by omega)).trans d5, (hRp 2968 _ (by omega) (by omega)).trans d6⟩
  · rcases htr with ⟨a1, a2, a3, a4, a5, v1, v2, v3, r1, r2, k1, k2, k3, k4⟩
    exact ⟨a1, a2, a3, a4, a5,
      (hRi 2912 (by omega) (by omega)).trans v1, (hRi 2936 (by omega) (by omega)).trans v2,
      (hRi 2960 (by omega) (by omega)).trans v3,
      (hi "heap_len" (by decide)).trans r1, (hi "heap_max" (by decide)).trans r2, k1, k2, k3, k4⟩
  · intro i hi'
    obtain ⟨fc, dl, h1, h2⟩ := hlt i hi'
    by_cases hil : i = lc
    · subst hil
      obtain ⟨v, hv⟩ := hfo
      exact ⟨v, dl, hv, by rw [hrvd i hi']; exact h2⟩
    · exact ⟨fc, dl, by rw [hrvt i hi' hil]; exact h1, by rw [hrvd i hi']; exact h2⟩
  · intro i hi'
    obtain ⟨fc, dl, h1, h2⟩ := hdt i hi'
    by_cases hil : i = dc
    · subst hil
      obtain ⟨v, hv⟩ := hfoD
      exact ⟨v, dl, hv, by rw [hrvdD i hi']; exact h2⟩
    · exact ⟨fc, dl, by rw [hrvtD i hi' hil]; exact h1, by rw [hrvdD i hi']; exact h2⟩
  · intro lv mt ws hs ss' ins f1 f2 f4 f5 f6 f7
    rw [hi "level" (by decide)] at f1; rw [hn "matches" (by decide)] at f2
    rw [hn "w_size" (by decide)] at f4; rw [hn "hash_size" (by decide)] at f5
    rw [hss2] at f6; rw [hn "insert" (by decide)] at f7
    have e6 := Option.some.inj f6; subst e6
    have elv := Option.some.inj (hlvl.symm.trans f1); subst elv
    refine ⟨fun _ => (hHG hs ws f5 f4).1, fun ha => absurd ha.1 (by omega)⟩

/-- The `longest_match` distance one position before `strstart + 1`: the Lazy distance disjunction at
`strstart`. -/
theorem dbS2_lazyDist0 {ss ms ws : Nat} (hss : ss < 2 ^ 32) (hss1 : 1 ≤ ss)
    (h1 : 1 ≤ (BitVec.ofNat 32 (ss + 1) - 1#32 - BitVec.ofNat 32 ms).toNat)
    (h2 : (BitVec.ofNat 32 (ss + 1) - 1#32 - BitVec.ofNat 32 ms).toNat ≤ ws - 262) :
    (let d := (BitVec.ofNat 32 (ss + 0) - 1#32 - BitVec.ofNat 32 (ms % 2 ^ 32)).toNat; 1 ≤ d ∧ d ≤ ws - 262) ∨
      (ms % 2 ^ 32 < ss + 0 ∧ ss + 0 - 1 - ms % 2 ^ 32 ≤ ws - 262) := by
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.add_zero] at h1 h2 ⊢
  have hm : ms % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (by decide)
  have hmm : ms % 2 ^ 32 % 2 ^ 32 = ms % 2 ^ 32 := Nat.mod_eq_of_lt hm
  rw [hmm]
  generalize ms % 2 ^ 32 = x at *
  have e1 : (ss + 1) % 2 ^ 32 = ss + 1 ∨ ss + 1 = 2 ^ 32 := by omega
  rcases e1 with e1 | e1
  · rw [e1] at h1 h2
    rw [Nat.mod_eq_of_lt hss]
    by_cases hx : x + 1 = ss
    · right; omega
    · left; constructor <;> omega
  · omega

/-- `dbS2_coreEmitMaL` with the full Lazy distance disjunction and the chain clause given directly. -/
theorem dbS2_coreEmitMaL0 {tags : TypeEnv} {gEnv : Env} {m1 m2 : Mem} {sb : BlockId} {soff : Int64}
    {dw : DeflateWitness} {look ss k sn se lc ml1 : Nat} {lvl : Int}
    (hc : DeflateStateInvCore tags gEnv m1 (.ptr sb soff) dw)
    (hsb : m2.blocks sb = m1.blocks sb)
    (hwin : m2.blocks dw.winBid = m1.blocks dw.winBid)
    (hprvB : ∀ pblk, m1.blocks dw.prevBid = some pblk → ∃ pblk', m2.blocks dw.prevBid = some pblk' ∧
      BlockMetaEq pblk pblk')
    (hhdB : ∀ hblk, m1.blocks dw.headBid = some hblk → ∃ hblk', m2.blocks dw.headBid = some hblk' ∧
      BlockMetaEq hblk hblk')
    (hpnp2 : ∀ ws, readNatField? tags m1 (.ptr dw.stBid 0) "internal_state" "w_size" = some ws →
      NonPtrBytes m2 dw.prevBid (2 * ws))
    (hst2 : HeapRwBlock m2 dw.stBid 5968 8)
    (hrf : ∀ fld, fld ∉ (dbS2_L10 : List String) →
      readField? tags m2 (.ptr dw.stBid 0) "internal_state" fld =
        readField? tags m1 (.ptr dw.stBid 0) "internal_state" fld)
    (_hml1 : readNatField? tags m1 (.ptr dw.stBid 0) "internal_state" "match_length" = some ml1)
    {ml2 : Nat} (hml2 : readNatField? tags m2 (.ptr dw.stBid 0) "internal_state" "match_length" = some ml2) (hml3 : ml2 ≤ 258)
    {ms2 : Nat} (hms2 : readNatField? tags m2 (.ptr dw.stBid 0) "internal_state" "match_start" = some ms2)
    {pm2 : Nat} (hpm2 : readNatField? tags m2 (.ptr dw.stBid 0) "internal_state" "prev_match" = some pm2)
    {pl2 : Nat} (hpl2 : readNatField? tags m2 (.ptr dw.stBid 0) "internal_state" "prev_length" = some pl2)
    (hpl258 : pl2 ≤ 258)
    (hc12 : ∀ ma ws, readIntField? tags m1 (.ptr dw.stBid 0) "internal_state" "match_available" = some ma →
      readNatField? tags m1 (.ptr dw.stBid 0) "internal_state" "w_size" = some ws → ma = 1 ∧ 3 ≤ ml2 →
      (let d := (BitVec.ofNat 32 (ss + k) - 1#32 - BitVec.ofNat 32 ms2).toNat; 1 ≤ d ∧ d ≤ ws - 262) ∨
      (ms2 < ss + k ∧ ss + k - 1 - ms2 ≤ ws - 262))
    (hlk1 : readNatField? tags m1 (.ptr dw.stBid 0) "internal_state" "lookahead" = some look)
    (hlk2 : readNatField? tags m2 (.ptr dw.stBid 0) "internal_state" "lookahead" = some (look - k))
    (hss1 : readNatField? tags m1 (.ptr dw.stBid 0) "internal_state" "strstart" = some ss)
    (hss2 : readNatField? tags m2 (.ptr dw.stBid 0) "internal_state" "strstart" = some (ss + k))
    (hsn1 : readNatField? tags m1 (.ptr dw.stBid 0) "internal_state" "sym_next" = some sn)
    (hsn2 : readNatField? tags m2 (.ptr dw.stBid 0) "internal_state" "sym_next" = some (sn + 3))
    (hse : readNatField? tags m1 (.ptr dw.stBid 0) "internal_state" "sym_end" = some se)
    (hsn3 : sn + 3 ≤ se) (hk : k ≤ look)
    (hdiff : ∀ bks, readIntField? tags m1 (.ptr dw.stBid 0) "internal_state" "block_start" = some bks →
      ((ss + k : Nat) : Int) - bks ≤ 2 ^ 30)
    (hlvl : readIntField? tags m1 (.ptr dw.stBid 0) "internal_state" "level" = some lvl) (hlvl0 : 0 < lvl)
    (hpend0 : readNatField? tags m1 (.ptr dw.stBid 0) "internal_state" "pending" = some 0)
    (hpb2 : ∀ pblk, m1.blocks dw.pbufBid = some pblk → ∃ pblk', m2.blocks dw.pbufBid = some pblk' ∧
      pblk'.kind = pblk.kind ∧ pblk'.perm = pblk.perm ∧ pblk'.size = pblk.size ∧ pblk'.align = pblk.align ∧
      ∀ lb, readNatField? tags m1 (.ptr dw.stBid 0) "internal_state" "lit_bufsize" = some lb →
        ∀ j < sn + 3, ∃ u : UInt8, pblk'.bytes (lb + j) = .byte u)
    (hlc : lc < 573)
    (hrv : ∀ (off : Nat), 2748 ≤ off → off + 8 ≤ 5900 → ∀ (ty : CTy), sizeofTy tags ty ≤ 8 →
      Sem.readVal tags m2 dw.stBid (Int64.ofNat off) ty = Sem.readVal tags m1 dw.stBid (Int64.ofNat off) ty)
    (hrvt : ∀ i < 573, i ≠ lc →
      Sem.readVal tags m2 dw.stBid (Int64.ofNat (212 + 4 * i)) (.int .u16) =
        Sem.readVal tags m1 dw.stBid (Int64.ofNat (212 + 4 * i)) (.int .u16))
    (hrvd : ∀ i < 573,
      Sem.readVal tags m2 dw.stBid (Int64.ofNat (212 + 4 * i + 2)) (.int .u16) =
        Sem.readVal tags m1 dw.stBid (Int64.ofNat (212 + 4 * i + 2)) (.int .u16))
    (hfo : ∃ v : BitVec 16,
      Sem.readVal tags m2 dw.stBid (Int64.ofNat (212 + 4 * lc)) (.int .u16) = some (.int .u16 v))
    {dc : Nat} (hdc : dc < 61)
    (hrvtD : ∀ i < 61, i ≠ dc →
      Sem.readVal tags m2 dw.stBid (Int64.ofNat (2504 + 4 * i)) (.int .u16) =
        Sem.readVal tags m1 dw.stBid (Int64.ofNat (2504 + 4 * i)) (.int .u16))
    (hrvdD : ∀ i < 61,
      Sem.readVal tags m2 dw.stBid (Int64.ofNat (2504 + 4 * i + 2)) (.int .u16) =
        Sem.readVal tags m1 dw.stBid (Int64.ofNat (2504 + 4 * i + 2)) (.int .u16))
    (hfoD : ∃ v : BitVec 16,
      Sem.readVal tags m2 dw.stBid (Int64.ofNat (2504 + 4 * dc)) (.int .u16) = some (.int .u16 v))
    (hsym2 : DeflateSymTreeInv tags m2 dw)
    {ih' : Nat}
    (hhs : ∀ hs, readNatField? tags m1 (.ptr dw.stBid 0) "internal_state" "hash_size" = some hs → ih' < hs)
    (hih2 : readNatField? tags m2 (.ptr dw.stBid 0) "internal_state" "ins_h" = some ih')
    (hHG : ∀ hs ws, readNatField? tags m1 (.ptr dw.stBid 0) "internal_state" "hash_size" = some hs →
      readNatField? tags m1 (.ptr dw.stBid 0) "internal_state" "w_size" = some ws →
      ValidPrevChain tags m2 dw.headBid dw.prevBid hs ws (ss + k) ∧
      ∀ i < hs, ∃ hv : BitVec 16,
        Sem.readVal tags m2 dw.headBid (Int64.ofNat (2 * i)) (.int .u16) = some (.int .u16 hv) ∧ hv.toNat < 2 * ws) :
    DeflateStateInvCoreLazy tags gEnv m2 (.ptr sb soff) dw := by
  have hn : ∀ fld, fld ∉ (dbS2_L10 : List String) →
      readNatField? tags m2 (.ptr dw.stBid 0) "internal_state" fld =
        readNatField? tags m1 (.ptr dw.stBid 0) "internal_state" fld :=
    fun fld hf => by unfold readNatField?; rw [hrf fld hf]
  have hi : ∀ fld, fld ∉ (dbS2_L10 : List String) →
      readIntField? tags m2 (.ptr dw.stBid 0) "internal_state" fld =
        readIntField? tags m1 (.ptr dw.stBid 0) "internal_state" fld :=
    fun fld hf => by unfold readIntField?; rw [hrf fld hf]
  have hzs : ∀ fld, readField? tags m2 (.ptr sb soff) "z_stream_s" fld =
      readField? tags m1 (.ptr sb soff) "z_stream_s" fld := fun _ => readField?_congr_block tags hsb
  have hR16 : ∀ off, 2748 ≤ off → off + 8 ≤ 5900 → Sem.readVal tags m2 dw.stBid (Int64.ofNat off) (.int .u16) =
      Sem.readVal tags m1 dw.stBid (Int64.ofNat off) (.int .u16) :=
    fun off h1 h2 => hrv off h1 h2 _ (by rw [sizeofTy_int]; decide)
  have hR8 : ∀ off, 2748 ≤ off → off + 8 ≤ 5900 → Sem.readVal tags m2 dw.stBid (Int64.ofNat off) (.int .u8) =
      Sem.readVal tags m1 dw.stBid (Int64.ofNat off) (.int .u8) :=
    fun off h1 h2 => hrv off h1 h2 _ (by rw [sizeofTy_int]; decide)
  have hRi : ∀ off, 2748 ≤ off → off + 8 ≤ 5900 → Sem.readVal tags m2 dw.stBid (Int64.ofNat off) (.int .i32) =
      Sem.readVal tags m1 dw.stBid (Int64.ofNat off) (.int .i32) :=
    fun off h1 h2 => hrv off h1 h2 _ (by rw [sizeofTy_int]; decide)
  have hRp : ∀ off t, 2748 ≤ off → off + 8 ≤ 5900 → Sem.readVal tags m2 dw.stBid (Int64.ofNat off) (.ptr t) =
      Sem.readVal tags m1 dw.stBid (Int64.ofNat off) (.ptr t) :=
    fun off t h1 h2 => hrv off h1 h2 _ (by rw [sizeofTy_ptr]; decide)
  rcases hc with ⟨hnd, _hhst, hs1, hs2, hs3, hop, had, hstrm_f, hstat, hwrap, hgz0, hsc,
    hw, hpbuf, hdesc, htr, hlt, hdt, hblt, hblc, hdep, _, _⟩
  refine ⟨hnd, hst2, (hzs _).trans hs1, (hzs _).trans hs2, (hzs _).trans hs3,
    by rw [hzs]; exact hop, by unfold readNatField? at had ⊢; rw [hzs]; exact had,
    (hrf "strm" (by decide)).trans hstrm_f,
    by rw [hi "status" (by decide)]; exact hstat,
    by rw [hi "wrap" (by decide), hi "status" (by decide)]; exact hwrap,
    by rw [hrf "gzhead" (by decide)]; exact hgz0,
    ?_, ?_, ?_, ?_, ?_, ?_,
    ?_,
    fun i hi' => by rw [hR16 _ (by omega) (by omega), hR16 _ (by omega) (by omega)]; exact hblt i hi',
    fun i hi' => by rw [hR16 _ (by omega) (by omega)]; exact hblc i hi',
    fun i hi' => by rw [hR8 _ (by omega) (by omega)]; exact hdep i hi',
    ?_, hsym2⟩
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
      obtain ⟨hv, hr, h2⟩ := (hHG hs ws f3 r2).2 i hi'
      exact ⟨hv, hr, h2⟩
    · rcases hpos with ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14, p15, wblk1,
        q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15,
        c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, hmwb1, hbytes1⟩
      have e5 : p5 = ss := Option.some.inj (q5.symm.trans hss1)
      have e7 : p7 = look := Option.some.inj (q7.symm.trans hlk1)
      subst e5 e7
      have hd := hdiff p1 q1
      exact ⟨p1, ml2, pm2, p4, p5 + k, ms2, p7 - k, pl2, p9, p10, p11, p12, p13, p14, p15, wblk1,
        (hi "block_start" (by decide)).trans q1, hml2,
        hpm2, (hi "match_available" (by decide)).trans q4,
        hss2, hms2, hlk2, hpl2,
        (hn "max_chain_length" (by decide)).trans q9, (hn "max_lazy_match" (by decide)).trans q10,
        (hn "good_match" (by decide)).trans q11, (hi "nice_match" (by decide)).trans q12,
        (hn "insert" (by decide)).trans q13, (hi "slid" (by decide)).trans q14,
        (hn "high_water" (by decide)).trans q15,
        by omega, by omega, c3, by omega, by omega, by push_cast at hd ⊢; omega, c7,
        fun h => by have := c8 h; omega, hpl258, hml3, c11,
        fun h => hc12 p4 ws q4 r2 h, hwin ▸ hmwb1, hbytes1⟩
  · rcases hpbuf with ⟨lb, pbs, poo, pend, sn0, se0, ol, sl, mt, bb, bv, bu, pblk,
      r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14,
      k1, k2, k3, k4, k5, k6, k7, k8, k9, k10, k11, k12, hmpb, pb2, pb3, pb4, pb5, _, _⟩
    have epd : pend = 0 := Option.some.inj (r5.symm.trans hpend0)
    have esn : sn0 = sn := Option.some.inj (r7.symm.trans hsn1)
    have ese : se0 = se := Option.some.inj (r8.symm.trans hse)
    subst epd esn ese
    obtain ⟨pblk', hpb', ek, ep, esz, eal, hby⟩ := hpb2 pblk hmpb
    exact ⟨lb, pbs, poo, 0, sn0 + 3, se0, ol, sl, mt, bb, bv, bu, pblk',
      (hn "lit_bufsize" (by decide)).trans r1, (hn "pending_buf_size" (by decide)).trans r2,
      (hrf "pending_buf" (by decide)).trans r3, (hrf "pending_out" (by decide)).trans r4,
      (hn "pending" (by decide)).trans r5, (hrf "sym_buf" (by decide)).trans r6,
      hsn2, (hn "sym_end" (by decide)).trans r8,
      (hn "opt_len" (by decide)).trans r9, (hn "static_len" (by decide)).trans r10,
      (hn "matches" (by decide)).trans r11, (hn "bi_buf" (by decide)).trans r12,
      (hi "bi_valid" (by decide)).trans r13, (hi "bi_used" (by decide)).trans r14,
      k1, k2, k3, k4, by omega, k6, k7, k8, k9, k10, k11, k12, hpb', ek.trans pb2, ep.trans pb3,
      by rw [esz]; exact pb4, by rw [eal]; exact pb5, fun j hj => absurd hj (by omega), hby lb r1⟩
  · rcases hdesc with ⟨b1, b2, b3, g1, g2, g3, d1, d2, d3, d4, d5, d6⟩
    exact ⟨b1, b2, b3, g1, g2, g3,
      (hRp 2904 _ (by omega) (by omega)).trans d1, (hRp 2920 _ (by omega) (by omega)).trans d2,
      (hRp 2928 _ (by omega) (by omega)).trans d3, (hRp 2944 _ (by omega) (by omega)).trans d4,
      (hRp 2952 _ (by omega) (by omega)).trans d5, (hRp 2968 _ (by omega) (by omega)).trans d6⟩
  · rcases htr with ⟨a1, a2, a3, a4, a5, v1, v2, v3, r1, r2, k1, k2, k3, k4⟩
    exact ⟨a1, a2, a3, a4, a5,
      (hRi 2912 (by omega) (by omega)).trans v1, (hRi 2936 (by omega) (by omega)).trans v2,
      (hRi 2960 (by omega) (by omega)).trans v3,
      (hi "heap_len" (by decide)).trans r1, (hi "heap_max" (by decide)).trans r2, k1, k2, k3, k4⟩
  · intro i hi'
    obtain ⟨fc, dl, h1, h2⟩ := hlt i hi'
    by_cases hil : i = lc
    · subst hil
      obtain ⟨v, hv⟩ := hfo
      exact ⟨v, dl, hv, by rw [hrvd i hi']; exact h2⟩
    · exact ⟨fc, dl, by rw [hrvt i hi' hil]; exact h1, by rw [hrvd i hi']; exact h2⟩
  · intro i hi'
    obtain ⟨fc, dl, h1, h2⟩ := hdt i hi'
    by_cases hil : i = dc
    · subst hil
      obtain ⟨v, hv⟩ := hfoD
      exact ⟨v, dl, hv, by rw [hrvdD i hi']; exact h2⟩
    · exact ⟨fc, dl, by rw [hrvtD i hi' hil]; exact h1, by rw [hrvdD i hi']; exact h2⟩
  · intro lv mt ws hs ss' ins f1 f2 f4 f5 f6 f7
    rw [hi "level" (by decide)] at f1; rw [hn "matches" (by decide)] at f2
    rw [hn "w_size" (by decide)] at f4; rw [hn "hash_size" (by decide)] at f5
    rw [hss2] at f6; rw [hn "insert" (by decide)] at f7
    have e6 := Option.some.inj f6; subst e6
    have elv := Option.some.inj (hlvl.symm.trans f1); subst elv
    refine ⟨fun _ => (hHG hs ws f5 f4).1, fun ha => absurd ha.1 (by omega)⟩

/-- `DeflateStateRestExtra` after the lazy-literal arm (`match_available = 1` kept). -/
theorem dbS2_restEmitMaL {tags : TypeEnv} {m1 m2 : Mem} {dw : DeflateWitness}
    {look ss k ml1 ins : Nat} {lvl : Int}
    (h : DeflateStateRestExtra tags m1 dw)
    (hrf : ∀ fld, fld ∉ dbS2_L10 →
      readField? tags m2 (.ptr dw.stBid 0) "internal_state" fld =
        readField? tags m1 (.ptr dw.stBid 0) "internal_state" fld)
    (hins : readNatField? tags m1 (.ptr dw.stBid 0) "internal_state" "insert" = some ins)
    (hHead : ∀ hs, readNatField? tags m1 (.ptr dw.stBid 0) "internal_state" "hash_size" = some hs →
      ∀ i < hs, ∃ hv : BitVec 16,
        Sem.readVal tags m2 dw.headBid (Int64.ofNat (2 * i)) (.int .u16) = some (.int .u16 hv) ∧
        (hv.toNat = 0 ∨ (hv.toNat + ins ≤ ss + k ∧ hv.toNat + 3 ≤ ss + look)))
    (hk : k ≤ look)
    (hml1 : readNatField? tags m1 (.ptr dw.stBid 0) "internal_state" "match_length" = some ml1)
    {ml2 : Nat} (hml2 : readNatField? tags m2 (.ptr dw.stBid 0) "internal_state" "match_length" = some ml2)
    (hml3 : 3 ≤ ml2 → ml2 ≤ look - k + 1)
    (hlk1 : readNatField? tags m1 (.ptr dw.stBid 0) "internal_state" "lookahead" = some look)
    (hlk2 : readNatField? tags m2 (.ptr dw.stBid 0) "internal_state" "lookahead" = some (look - k))
    (hss1 : readNatField? tags m1 (.ptr dw.stBid 0) "internal_state" "strstart" = some ss)
    (hss2 : readNatField? tags m2 (.ptr dw.stBid 0) "internal_state" "strstart" = some (ss + k))
    (hma1 : readIntField? tags m1 (.ptr dw.stBid 0) "internal_state" "match_available" = some 1)
    (hlvl : readIntField? tags m1 (.ptr dw.stBid 0) "internal_state" "level" = some lvl) (hlvl0 : 0 < lvl)
    (hlf : ∃ lf, readIntField? tags m1 (.ptr dw.stBid 0) "internal_state" "last_flush" = some lf ∧ lf ≠ -2) :
    DeflateStateRestExtraLazy tags m2 dw := by
  rcases h with ⟨⟨hbi, hgz, hmatch⟩, _, _⟩
  have hn : ∀ fld, fld ∉ dbS2_L10 →
      readNatField? tags m2 (.ptr dw.stBid 0) "internal_state" fld =
        readNatField? tags m1 (.ptr dw.stBid 0) "internal_state" fld :=
    fun fld hf => by unfold readNatField?; rw [hrf fld hf]
  have hi : ∀ fld, fld ∉ dbS2_L10 →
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
  · intro ml ma lk lv sg lf bs ss' ins' f1 f2 f3 f4 f5 f6 f7 f8 f9
    rw [hml2] at f1; rw [hlk2] at f3; rw [hss2] at f8; rw [hi "match_available" (by decide), hma1] at f2
    rw [hi "level" (by decide)] at f4
    rw [hi "strategy" (by decide)] at f5; rw [hi "last_flush" (by decide)] at f6
    rw [hi "block_start" (by decide)] at f7; rw [hn "insert" (by decide)] at f9
    have e1 := Option.some.inj f1; have e2 := Option.some.inj f2
    have e3 := Option.some.inj f3
    have e8 := Option.some.inj f8
    subst e1 e2 e3 e8
    have hm := hmatch ml1 1 look lv sg lf bs ss ins' hml1 hma1 hlk1 f4 f5 f6 f7 hss1 f9
    obtain ⟨g1, g2, g3, g4, g5⟩ := hm.2.1 rfl
    refine ⟨fun h3 => ⟨rfl, hml3 h3⟩, fun _ => ⟨g1, g2, g3, g4, by push_cast; omega⟩, fun h3 => ?_⟩
    exact hm.2.2 (by omega)
  · intro lv mt hs ws ss' ins' f1 f2 f3 f4 f5 f6
    rw [hss2] at f5
    rw [hi "level" (by decide)] at f1; rw [hn "matches" (by decide)] at f2
    rw [hn "hash_size" (by decide)] at f3; rw [hn "w_size" (by decide)] at f4
    rw [hn "insert" (by decide)] at f6
    have e5 := Option.some.inj f5; subst e5
    have elv := Option.some.inj (hlvl.symm.trans f1); subst elv
    have ei := Option.some.inj (hins.symm.trans f6); subst ei
    refine ⟨fun _ i hi' => ?_, fun ha => absurd ha.1 (by omega)⟩
    obtain ⟨hv, hrv, hc⟩ := hHead hs f3 i hi'
    exact ⟨hv, hrv, by omega⟩
  · intro lv mt hs ws ss' lk' f1 f2 f3 f4 f5 f6
    rw [hi "level" (by decide)] at f1; rw [hn "matches" (by decide)] at f2
    rw [hn "hash_size" (by decide)] at f3; rw [hn "w_size" (by decide)] at f4
    rw [hss2] at f5; rw [hlk2] at f6
    have e5 := Option.some.inj f5; have e6 := Option.some.inj f6; subst e5 e6
    have elv := Option.some.inj (hlvl.symm.trans f1); subst elv
    refine ⟨fun _ i hi' => ?_, fun ha => absurd ha.1 (by omega)⟩
    obtain ⟨hv, hrv, hc⟩ := hHead hs f3 i hi'
    exact ⟨hv, hrv, by omega⟩
  · intro lk lv lf bs ss' f1 f2 f3 f4 f5
    rw [hi "level" (by decide)] at f2; rw [hi "last_flush" (by decide)] at f3
    obtain ⟨lf0, hlf0, hne⟩ := hlf
    have elv := Option.some.inj (hlvl.symm.trans f2)
    have elf := Option.some.inj (hlf0.symm.trans f3)
    exact ⟨fun h0 => absurd h0 (by omega), fun h2 => absurd h2 (by omega)⟩

end Zlib.Proof

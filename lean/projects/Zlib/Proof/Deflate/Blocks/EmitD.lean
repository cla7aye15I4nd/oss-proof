import Zlib.Proof.Deflate.Blocks.Emit
import Zlib.Proof.Deflate.Blocks.EmitStep

/-!
# Emission lemmas for a `_tr_tally_dist` step (`Zlib.Proof.DeflateBlocksEmitD`)

Copies of `deflateStateRestExtra_emit`, `deflateStateInvCore_emit`, `deflateStateInv_emit` and
`emit_step_and_pre2` where the changed state fields also include `dyn_dtree`: one `dyn_dtree`
frequency slot (`2504 + 4 * dc`) may change in addition to one `dyn_ltree` slot.
-/

namespace Zlib.Proof

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate

theorem deflateStateRestExtra_emitD {tags : TypeEnv} {m1 m2 : Mem} {dw : DeflateWitness}
    {look ss ml1 k : Nat} {lvl : Int}
    (h : DeflateStateRestExtra tags m1 dw)
    (hrf : ∀ fld, fld ∉ (["match_length", "lookahead", "strstart", "sym_next", "dyn_ltree", "dyn_dtree"] : List String) →
      readField? tags m2 (.ptr dw.stBid 0) "internal_state" fld =
        readField? tags m1 (.ptr dw.stBid 0) "internal_state" fld)
    (hhd : m2.blocks dw.headBid = m1.blocks dw.headBid)
    (hml1 : readNatField? tags m1 (.ptr dw.stBid 0) "internal_state" "match_length" = some ml1)
    (hml2 : readNatField? tags m2 (.ptr dw.stBid 0) "internal_state" "match_length" = some 0)
    (hlk1 : readNatField? tags m1 (.ptr dw.stBid 0) "internal_state" "lookahead" = some look)
    (hlk2 : readNatField? tags m2 (.ptr dw.stBid 0) "internal_state" "lookahead" = some (look - k))
    (hss1 : readNatField? tags m1 (.ptr dw.stBid 0) "internal_state" "strstart" = some ss)
    (hss2 : readNatField? tags m2 (.ptr dw.stBid 0) "internal_state" "strstart" = some (ss + k))
    (hma : readIntField? tags m1 (.ptr dw.stBid 0) "internal_state" "match_available" = some 0)
    (hlvl : readIntField? tags m1 (.ptr dw.stBid 0) "internal_state" "level" = some lvl) (hlvl0 : 0 < lvl)
    (hlf : ∃ lf, readIntField? tags m1 (.ptr dw.stBid 0) "internal_state" "last_flush" = some lf ∧ lf ≠ -2) :
    DeflateStateRestExtra tags m2 dw := by
  rcases h with ⟨⟨hbi, hgz, hmatch⟩, hstrict, _⟩
  have hn : ∀ fld, fld ∉ (["match_length", "lookahead", "strstart", "sym_next", "dyn_ltree", "dyn_dtree"] : List String) →
      readNatField? tags m2 (.ptr dw.stBid 0) "internal_state" fld =
        readNatField? tags m1 (.ptr dw.stBid 0) "internal_state" fld :=
    fun fld hf => by unfold readNatField?; rw [hrf fld hf]
  have hi : ∀ fld, fld ∉ (["match_length", "lookahead", "strstart", "sym_next", "dyn_ltree", "dyn_dtree"] : List String) →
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
    rw [hml2] at f1; rw [hlk2] at f3; rw [hss2] at f8
    rw [hi "match_available" (by decide)] at f2; rw [hi "level" (by decide)] at f4
    rw [hi "strategy" (by decide)] at f5; rw [hi "last_flush" (by decide)] at f6
    rw [hi "block_start" (by decide)] at f7; rw [hn "insert" (by decide)] at f9
    have e1 := Option.some.inj f1; have e2 := Option.some.inj (hma.symm.trans f2)
    have e3 := Option.some.inj f3
    subst e1 e2 e3
    refine ⟨fun h3 => absurd h3 (by omega), fun h1' => absurd h1' (by decide), fun h3 => ?_⟩
    exact (hmatch ml1 0 look lv sg lf bs ss ins hml1 hma hlk1 f4 f5 f6 f7 hss1 f9).2.2 (by omega)
  · intro lv mt hs ws ss' ins f1 f2 f3 f4 f5 f6
    rw [hss2] at f5
    rw [hi "level" (by decide)] at f1; rw [hn "matches" (by decide)] at f2
    rw [hn "hash_size" (by decide)] at f3; rw [hn "w_size" (by decide)] at f4
    rw [hn "insert" (by decide)] at f6
    have e5 := Option.some.inj f5; subst e5
    have elv := Option.some.inj (hlvl.symm.trans f1); subst elv
    obtain ⟨hh1, _⟩ := hstrict.1 lvl mt hs ws ss ins f1 f2 f3 f4 hss1 f6
    refine ⟨fun ho i hi' => ?_, fun ha => absurd ha.1 (by omega)⟩
    obtain ⟨hv, hrv, hlt⟩ := hh1 ho i hi'
    exact ⟨hv, by rw [readVal_eq_of_blocks_eq tags hhd]; exact hrv, by omega⟩
  · exact dbA2_hz_shift hstrict.2 (fun fld hm => hrf fld (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm ⊢
      rcases hm with rfl | rfl | rfl | rfl <;> decide)) hhd hss1 hlk1 hss2 hlk2 (by omega)
  · intro lk lv lf bs ss' f1 f2 f3 f4 f5
    rw [hi "level" (by decide)] at f2; rw [hi "last_flush" (by decide)] at f3
    obtain ⟨lf0, hlf0, hne⟩ := hlf
    have elv := Option.some.inj (hlvl.symm.trans f2)
    have elf := Option.some.inj (hlf0.symm.trans f3)
    exact ⟨fun h0 => absurd h0 (by omega), fun h2 => absurd h2 (by omega)⟩

theorem deflateStateInvCore_emitD {tags : TypeEnv} {gEnv : Env} {m1 m2 : Mem} {sb : BlockId} {soff : Int64}
    {dw : DeflateWitness} {look ss k sn se lc dc : Nat} {lvl : Int}
    (hc : DeflateStateInvCore tags gEnv m1 (.ptr sb soff) dw)
    (hstr : DeflateStrictHeadExtra tags m1 dw)
    (hsb : m2.blocks sb = m1.blocks sb)
    (hwin : m2.blocks dw.winBid = m1.blocks dw.winBid)
    (hprv : m2.blocks dw.prevBid = m1.blocks dw.prevBid)
    (hhd : m2.blocks dw.headBid = m1.blocks dw.headBid)
    (hst2 : HeapRwBlock m2 dw.stBid 5968 8)
    (hrf : ∀ fld, fld ∉ (["match_length", "lookahead", "strstart", "sym_next", "dyn_ltree", "dyn_dtree"] : List String) →
      readField? tags m2 (.ptr dw.stBid 0) "internal_state" fld =
        readField? tags m1 (.ptr dw.stBid 0) "internal_state" fld)
    (hml2 : readNatField? tags m2 (.ptr dw.stBid 0) "internal_state" "match_length" = some 0)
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
    (hdc : dc < 61)
    (hrvtD : ∀ i < 61, i ≠ dc →
      Sem.readVal tags m2 dw.stBid (Int64.ofNat (2504 + 4 * i)) (.int .u16) =
        Sem.readVal tags m1 dw.stBid (Int64.ofNat (2504 + 4 * i)) (.int .u16))
    (hrvdD : ∀ i < 61,
      Sem.readVal tags m2 dw.stBid (Int64.ofNat (2504 + 4 * i + 2)) (.int .u16) =
        Sem.readVal tags m1 dw.stBid (Int64.ofNat (2504 + 4 * i + 2)) (.int .u16))
    (hfoD : ∃ v : BitVec 16,
      Sem.readVal tags m2 dw.stBid (Int64.ofNat (2504 + 4 * dc)) (.int .u16) = some (.int .u16 v))
    (hsym2 : DeflateSymTreeInv tags m2 dw) :
    DeflateStateInvCore tags gEnv m2 (.ptr sb soff) dw := by
  have hn : ∀ fld, fld ∉ (["match_length", "lookahead", "strstart", "sym_next", "dyn_ltree", "dyn_dtree"] : List String) →
      readNatField? tags m2 (.ptr dw.stBid 0) "internal_state" fld =
        readNatField? tags m1 (.ptr dw.stBid 0) "internal_state" fld :=
    fun fld hf => by unfold readNatField?; rw [hrf fld hf]
  have hi : ∀ fld, fld ∉ (["match_length", "lookahead", "strstart", "sym_next", "dyn_ltree", "dyn_dtree"] : List String) →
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
    hw, hpbuf, hdesc, htr, hlt, hdt, hblt, hblc, hdep, hchain, _⟩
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
      (hrf "prev" (by decide)).trans r6, hpb.congr_blocks hprv,
      fun blk hb => hpba blk (hprv ▸ hb), hpnp.congr_block hprv, ?_, ?_⟩
    · rcases hhash with ⟨ih, hb, hs, hm, hsh, hblk, f1, f2, f3, f4, f5, g1, g2, g3, g4, g5, g6, g7,
        f6, hmb, k1, k2, k3, k4, k5, hrd⟩
      exact ⟨ih, hb, hs, hm, hsh, hblk,
        (hn "ins_h" (by decide)).trans f1, (hn "hash_bits" (by decide)).trans f2,
        (hn "hash_size" (by decide)).trans f3, (hn "hash_mask" (by decide)).trans f4,
        (hn "hash_shift" (by decide)).trans f5,
        g1, g2, g3, g4, g5, g6, g7,
        (hrf "head" (by decide)).trans f6, hhd ▸ hmb, k1, k2, k3, k4, k5,
        fun i hi' => by rw [readVal_eq_of_blocks_eq tags hhd]; exact hrd i hi'⟩
    · rcases hpos with ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14, p15, wblk1,
        q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15,
        c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, hmwb1, hbytes1⟩
      have e5 : p5 = ss := Option.some.inj (q5.symm.trans hss1)
      have e7 : p7 = look := Option.some.inj (q7.symm.trans hlk1)
      subst e5 e7
      have hd := hdiff p1 q1
      exact ⟨p1, 0, p3, p4, p5 + k, p6, p7 - k, p8, p9, p10, p11, p12, p13, p14, p15, wblk1,
        (hi "block_start" (by decide)).trans q1, hml2,
        (hn "prev_match" (by decide)).trans q3, (hi "match_available" (by decide)).trans q4,
        hss2, (hn "match_start" (by decide)).trans q6, hlk2, (hn "prev_length" (by decide)).trans q8,
        (hn "max_chain_length" (by decide)).trans q9, (hn "max_lazy_match" (by decide)).trans q10,
        (hn "good_match" (by decide)).trans q11, (hi "nice_match" (by decide)).trans q12,
        (hn "insert" (by decide)).trans q13, (hi "slid" (by decide)).trans q14,
        (hn "high_water" (by decide)).trans q15,
        by omega, by omega, c3, by omega, by omega, by push_cast at hd ⊢; omega, c7,
        fun h => by have := c8 h; omega, c9, by omega, c11,
        fun h => absurd h.2 (by omega), hwin ▸ hmwb1, hbytes1⟩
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
    obtain ⟨c2, _⟩ := hchain lvl mt ws hs ss ins f1 f2 f4 f5 hss1 f7
    obtain ⟨hh1, _⟩ := hstr.1 lvl mt hs ws ss ins f1 f2 f5 f4 hss1 f7
    refine ⟨fun ho => ?_, fun ha => absurd ha.1 (by omega)⟩
    refine (validPrevChain_add k (c2 ho) (fun i hi' hv hrv' => ?_)).congr_blocks hhd hprv
    obtain ⟨hv', hrv'', hlt'⟩ := hh1 ho i hi'
    rw [hrv''] at hrv'
    simp only [Option.some.injEq] at hrv'
    have := eq_of_heq (Val.int.inj hrv').2
    subst this
    omega

/-- Full `DeflateStateInv` after an emission step. -/
theorem deflateStateInv_emitD {tags : TypeEnv} {gEnv : Env} {m1 m2 : Mem} {sb : BlockId} {soff : Int64}
    {dw : DeflateWitness} {look ss k ml1 : Nat} {lvl : Int}
    (hinv : DeflateStateInv tags gEnv m1 (.ptr sb soff) dw)
    (hcore : DeflateStateInvCore tags gEnv m2 (.ptr sb soff) dw)
    (hrf : ∀ fld, fld ∉ (["match_length", "lookahead", "strstart", "sym_next", "dyn_ltree", "dyn_dtree"] : List String) →
      readField? tags m2 (.ptr dw.stBid 0) "internal_state" fld =
        readField? tags m1 (.ptr dw.stBid 0) "internal_state" fld)
    (hhd : m2.blocks dw.headBid = m1.blocks dw.headBid)
    (hml1 : readNatField? tags m1 (.ptr dw.stBid 0) "internal_state" "match_length" = some ml1)
    (hml2 : readNatField? tags m2 (.ptr dw.stBid 0) "internal_state" "match_length" = some 0)
    (hlk1 : readNatField? tags m1 (.ptr dw.stBid 0) "internal_state" "lookahead" = some look)
    (hlk2 : readNatField? tags m2 (.ptr dw.stBid 0) "internal_state" "lookahead" = some (look - k))
    (hss1 : readNatField? tags m1 (.ptr dw.stBid 0) "internal_state" "strstart" = some ss)
    (hss2 : readNatField? tags m2 (.ptr dw.stBid 0) "internal_state" "strstart" = some (ss + k))
    (hma : readIntField? tags m1 (.ptr dw.stBid 0) "internal_state" "match_available" = some 0)
    (hlvl : readIntField? tags m1 (.ptr dw.stBid 0) "internal_state" "level" = some lvl) (hlvl0 : 0 < lvl)
    (hlf : ∃ lf, readIntField? tags m1 (.ptr dw.stBid 0) "internal_state" "last_flush" = some lf ∧ lf ≠ -2) :
    DeflateStateInv tags gEnv m2 (.ptr sb soff) dw :=
  ⟨hcore, deflateStateRestExtra_emitD hinv.2 hrf hhd hml1 hml2 hlk1 hlk2 hss1 hss2 hma hlvl hlvl0 hlf⟩

theorem emit_step_and_pre2D {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m1 m2 : Mem} {os : OSState} {stBid : BlockId} {flush : BitVec IntKind.i32.bits}
    {look ss k sn se : Nat}
    (hp : DeflateFastPre2 prog gEnv m0 os0 m1 os [.ptr stBid 0, .int .i32 flush])
    (hlib2 : LibGlobalsOk prog gEnv m0 os0 m2 os)
    (heff : ∀ (sb : BlockId) (soff : Int64) (dw : DeflateWitness), dw.stBid = stBid →
      DeflateStateInv prog.tags gEnv m1 (.ptr sb soff) dw →
      LocalEffect m1 m2 os os [] (fun b => b = dw.stBid ∨ b = dw.pbufBid) (fun _ => False) (fun _ => False))
    (hinv2 : ∀ sb soff dw, dw.stBid = stBid → DeflateStateInv prog.tags gEnv m1 (.ptr sb soff) dw →
      DeflateStateInv prog.tags gEnv m2 (.ptr sb soff) dw)
    (hrf : ∀ fld, fld ∉ (["match_length", "lookahead", "strstart", "sym_next", "dyn_ltree", "dyn_dtree"] : List String) →
      readField? prog.tags m2 (.ptr stBid 0) "internal_state" fld =
        readField? prog.tags m1 (.ptr stBid 0) "internal_state" fld)
    (hlk1 : readNatField? prog.tags m1 (.ptr stBid 0) "internal_state" "lookahead" = some look)
    (hlk2 : readNatField? prog.tags m2 (.ptr stBid 0) "internal_state" "lookahead" = some (look - k))
    (hss1 : readNatField? prog.tags m1 (.ptr stBid 0) "internal_state" "strstart" = some ss)
    (hss2 : readNatField? prog.tags m2 (.ptr stBid 0) "internal_state" "strstart" = some (ss + k))
    (hsn1 : readNatField? prog.tags m1 (.ptr stBid 0) "internal_state" "sym_next" = some sn)
    (hsn2 : readNatField? prog.tags m2 (.ptr stBid 0) "internal_state" "sym_next" = some (sn + 3))
    (hse : readNatField? prog.tags m1 (.ptr stBid 0) "internal_state" "sym_end" = some se)
    (hk1 : 1 ≤ k) (hk2 : k ≤ look) (hk3 : k ≤ 258) :
    DeflateBlockStep prog gEnv m0 os0 m1 os [.ptr stBid 0, .int .i32 flush] m2 ∧
    dbA1_FastPreO prog gEnv m0 os0 m2 os [.ptr stBid 0, .int .i32 flush] ∧
    (sn + 6 ≤ se → DeflateFastPre2 prog gEnv m0 os0 m2 os [.ptr stBid 0, .int .i32 flush]) := by
  rcases hp with ⟨⟨⟨hlib, sPtr, flush', strmPtr, sb, soff, dw, nI, nO, aI, aO, hargs, hsp, hstrm, hf0, hf5,
      htc, hinv, hstatus, hti, hto, hlvl_or, hpo, hpend, hsb, hfresh, hm0sb, hsberr,
      r_ni, r_ai, r_no, r_ao, haO, hwr, hdisj, hin_or⟩, sP2, fl2, lvl, hargs2, hlvl, hlvl0, hma⟩,
      stB3, fl3, hargs3, hx⟩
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
  have hunch : ∀ b, (m1.blocks b).isSome = true → b ≠ dw.stBid → b ≠ dw.pbufBid →
      m2.blocks b = m1.blocks b := fun b hs h1 h2 =>
    heff'.2.2.1 b hs (touchesBlock_nil _) (by rintro (e | e) <;> contradiction) id
  rcases htc with ⟨_, _, sblk, hpeq, hsblk, hsperm, hsin, hsal⟩; cases hpeq
  have hsb2 : m2.blocks sb = m1.blocks sb := hunch sb (by simp [hsblk]) hsb'.1 hsb'.2.2.2.2
  have hzs : ∀ fld, readField? prog.tags m2 (.ptr sb soff) "z_stream_s" fld =
      readField? prog.tags m1 (.ptr sb soff) "z_stream_s" fld := fun _ => readField?_congr_block _ hsb2
  have hzsN : ∀ fld, readNatField? prog.tags m2 (.ptr sb soff) "z_stream_s" fld =
      readNatField? prog.tags m1 (.ptr sb soff) "z_stream_s" fld := fun _ => readNatField?_congr_block _ hsb2
  have hzsI : ∀ fld, readIntField? prog.tags m2 (.ptr sb soff) "z_stream_s" fld =
      readIntField? prog.tags m1 (.ptr sb soff) "z_stream_s" fld := fun _ => readIntField?_congr_block _ hsb2
  have hn : ∀ fld, fld ∉ (["match_length", "lookahead", "strstart", "sym_next", "dyn_ltree", "dyn_dtree"] : List String) →
      readNatField? prog.tags m2 (.ptr dw.stBid 0) "internal_state" fld =
        readNatField? prog.tags m1 (.ptr dw.stBid 0) "internal_state" fld :=
    fun fld hf => by unfold readNatField?; rw [hrf fld hf]
  have hi : ∀ fld, fld ∉ (["match_length", "lookahead", "strstart", "sym_next", "dyn_ltree", "dyn_dtree"] : List String) →
      readIntField? prog.tags m2 (.ptr dw.stBid 0) "internal_state" fld =
        readIntField? prog.tags m1 (.ptr dw.stBid 0) "internal_state" fld :=
    fun fld hf => by unfold readIntField?; rw [hrf fld hf]
  have hlz : (lvl == 0) = false := beq_false_of_ne (by omega)
  have hS : ∀ b, (b = dw.stBid ∨ b = dw.pbufBid) →
      (b = sb ∨ b ∈ dw.ownedList ∨ (aO < aO ∧ PtrBlock nO = some b)) := by
    rintro b (h | h) <;> subst h <;> simp [DeflateWitness.ownedList]
  have hfpS := LocalEffect.to_framePreserved heff' (allowed := fun b => b = dw.stBid ∨ b = dw.pbufBid)
    (fun _ _ hna => ⟨touchesBlock_nil _, hna, id⟩) (fun _ _ _ => id)
  have hfpS' : FramePreserved m1 m2 (fun b => b = sb ∨ b ∈ dw.ownedList ∨ (aO < aO ∧ PtrBlock nO = some b)) :=
    ⟨fun b hs hna => hfpS.1 b hs (fun h => hna (hS b h)),
     fun b blk h0 h1 hna => hfpS.2 b blk h0 h1 (fun h => hna (hS b h))⟩
  refine ⟨⟨hlib2, flush, sb, soff, dw, nI, nI, nO, nO, aI, aI, aO, aO, rfl, hinv, hinvM2,
    fun h => h.congr_block hsb2, hzs "msg", r_ni, r_ai, r_no, r_ao,
    (hzs _).trans r_ni, (hzsN _).trans r_ai, (hzs _).trans r_no, (hzsN _).trans r_ao,
    Nat.le_refl _, Nat.le_refl _, fun _ => rfl, fun h => absurd h (Nat.lt_irrefl _), fun _ => rfl,
    fun h => absurd h (Nat.lt_irrefl _), Or.inl (Or.inl ?_), fun fld hm => hrf fld ?_,
    PreservesOutsideRange.of_blocks_eq hsb2, ?_, localEffect_tighten_gen heff' hfpS'⟩, ?_⟩
  · unfold deflateEmitTuple
    simp only [hn "match_available" (by decide), hi "level" (by decide),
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
    have := hunch b (by simp [hb]) hnst hnpb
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
    have hob2 : m2.blocks ob = m1.blocks ob := hunch ob (by simp [hob]) hob_n.1.1 hob_n.1.2.2.2.2
    exact Or.inr ⟨ob, ooff, oblk, rfl, hob2.trans hob, hoperm, hoin⟩
  have hFP : dbA1_FastPreO prog gEnv m0 os0 m2 os [.ptr dw.stBid 0, .int .i32 flush] := by
    refine ⟨⟨hlib2, .ptr dw.stBid 0, flush, .ptr sb soff, sb, soff, dw, nI, nO, aI, aO,
        rfl, rfl, rfl, hf0, hf5, ⟨sb, soff, sblk, rfl, hsb2.trans hsblk, hsperm, hsin, hsal⟩, hinvM2,
        ?_, ?_, ?_, ?_, (hrf "pending_out" (by decide)).trans hpo, (hn "pending" (by decide)).trans hpend,
        hsb, hfresh, hm0sb, hsberr, (hzs _).trans r_ni, (hzsN _).trans r_ai, (hzs _).trans r_no,
        (hzsN _).trans r_ao, haO, hwr2, hdisj, ?_⟩,
      .ptr dw.stBid 0, flush, lvl, rfl, (hi "level" (by decide)).trans hlvl, hlvl0,
      (hi "match_available" (by decide)).trans hma⟩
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
        have hib2 : m2.blocks ib = m1.blocks ib := hunch ib (by simp [hib]) hib_n.1.1 hib_n.1.2.2.2.2
        exact Or.inr ⟨⟨ib, ioff, iblk, rfl, hib2.trans hib, hiin, hiby⟩, hdI, hne⟩
  refine ⟨hFP, fun hnoflush => ⟨hFP, dw.stBid, flush, rfl, ?_⟩⟩
  · obtain ⟨⟨lf, hlf, hlf2⟩, _, hx3, hx4, hx5⟩ := hx
    refine ⟨⟨lf, (hi "last_flush" (by decide)).trans hlf, hlf2⟩, fun sn' se' h1 h2 => ?_,
      fun ss' bs sn' se' h1 h2 h3 h4 => ?_, fun bv hb => hx4 bv ((hi "bi_valid" (by decide)).symm.trans hb),
      dbA2_loopX_emit hx5 (fun fld hm => hrf fld (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with rfl | rfl | rfl | rfl | rfl <;> decide)) hsn1 hsn2 hss1 hss2 hk1 hma hstatus⟩
    · rw [hsn2] at h1; rw [hn "sym_end" (by decide)] at h2
      have := Option.some.inj h1; have := Option.some.inj (hse.symm.trans h2); omega
    · rw [hss2] at h1; rw [hi "block_start" (by decide)] at h2; rw [hsn2] at h3
      rw [hn "sym_end" (by decide)] at h4
      have e1 := Option.some.inj h1; have e3 := Option.some.inj h3
      have e4 := Option.some.inj (hse.symm.trans h4)
      subst e1 e3 e4
      obtain ⟨ma, hm, hm0, hm1, this⟩ := hx3 ss bs sn se hss1 h2 hsn1 hse
      refine ⟨ma, (hi "match_available" (by decide)).trans hm, hm0, hm1, ?_⟩
      push_cast
      omega

end Zlib.Proof

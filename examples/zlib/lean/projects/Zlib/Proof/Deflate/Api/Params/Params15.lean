import Zlib.Proof.Deflate.Api.Params.Params14

/-!
# `deflateParams` segment 4g, invariant preservation (`Zlib.Proof.DeflateApiParams15`)

`dap_preserve`: `DeflateStateInv` after writes of the S7/S8 fields `dapW` (`level`, `strategy`, `matches`, `slid` and
the four parameters) and of the `head` / `prev` blocks, given the new level-indexed clauses.  The written state
fields lie below offset 212 or above 5881, so the tree / `bl_count` / `depth` bytes in `[212, 5881)` are kept
(`MidBytesEq`).  Adapted from `DeflateStateInv.preserve_lo`.
-/

namespace Zlib.Proof.DeflateApiParams

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate Zlib.Proof

/-- The `internal_state` fields written by S7a–S8. -/
def dapW : List String :=
  ["good_match", "max_lazy_match", "nice_match", "max_chain_length", "level", "strategy", "matches", "slid"]

def MidBytesEq (m m' : Mem) (b : BlockId) : Prop :=
  ∀ blk, m.blocks b = some blk → ∃ blk', m'.blocks b = some blk' ∧ BlockMetaEq blk blk' ∧
    ∀ i, 212 ≤ i → i < 5881 → blk'.bytes i = blk.bytes i

theorem MidBytesEq.readVal {tags : TypeEnv} {m m' : Mem} {b : BlockId}
    (h : MidBytesEq m m' b) (hb : ∃ blk, m.blocks b = some blk) (n : Nat) (ty : CTy)
    (hlo : 212 ≤ n) (hhi : n + sizeofTy tags ty ≤ 5881) :
    Sem.readVal tags m' b (Int64.ofNat n) ty = Sem.readVal tags m b (Int64.ofNat n) ty := by
  obtain ⟨blk, hblk⟩ := hb
  obtain ⟨blk', hblk', hmeta, hbytes⟩ := h blk hblk
  have hnat : (Int64.ofNat n).toInt.toNat = n := by
    rw [int64_ofNat_toInt_dw (by omega), Int.toNat_natCast]
  refine readVal_eq_of_bytes_agree_dw hblk hblk' hmeta.1 hmeta.2.2.2.2 fun i hi => ?_
  rw [hnat]; exact hbytes _ (by omega) (by omega)

set_option maxHeartbeats 1600000 in
theorem dap_preserve {tags : TypeEnv} {gEnv : Env} {m m' : Mem} {strmPtr : Val} {dw : DeflateWitness}
    (h : DeflateStateInv tags gEnv m strmPtr dw)
    (hwin : m'.blocks dw.winBid = m.blocks dw.winBid)
    (hpbf : m'.blocks dw.pbufBid = m.blocks dw.pbufBid)
    (hstrm :
      readField? tags m' strmPtr "z_stream_s" "state" = readField? tags m strmPtr "z_stream_s" "state" ∧
      readField? tags m' strmPtr "z_stream_s" "zalloc" = readField? tags m strmPtr "z_stream_s" "zalloc" ∧
      readField? tags m' strmPtr "z_stream_s" "zfree" = readField? tags m strmPtr "z_stream_s" "zfree" ∧
      readField? tags m' strmPtr "z_stream_s" "opaque" = readField? tags m strmPtr "z_stream_s" "opaque" ∧
      readNatField? tags m' strmPtr "z_stream_s" "adler" = readNatField? tags m strmPtr "z_stream_s" "adler")
    (hheap : HeapRwBlock m' dw.stBid 5968 8)
    (hmid : MidBytesEq m m' dw.stBid)
    (hsz2 : sizeofTy tags (.int .u16) = 2) (hsz1 : sizeofTy tags (.int .u8) = 1)
    (hsz4 : sizeofTy tags (.int .i32) = 4)
    (hrf : ∀ fld, fld ∉ dapW →
      readField? tags m' (.ptr dw.stBid 0) "internal_state" fld =
        readField? tags m (.ptr dw.stBid 0) "internal_state" fld)
    (hlv : ∃ lv, readIntField? tags m' (.ptr dw.stBid 0) "internal_state" "level" = some lv ∧ 0 ≤ lv ∧ lv ≤ 9)
    (hsg : ∃ sg, readIntField? tags m' (.ptr dw.stBid 0) "internal_state" "strategy" = some sg ∧ 0 ≤ sg ∧ sg ≤ 4)
    (hsl : ∃ sl, readIntField? tags m' (.ptr dw.stBid 0) "internal_state" "slid" = some sl ∧ (sl = 0 ∨ sl = 1))
    (hmt : ∃ x, readNatField? tags m' (.ptr dw.stBid 0) "internal_state" "matches" = some x)
    (hmc : ∃ x, readNatField? tags m' (.ptr dw.stBid 0) "internal_state" "max_chain_length" = some x)
    (hml : ∃ x, readNatField? tags m' (.ptr dw.stBid 0) "internal_state" "max_lazy_match" = some x)
    (hgm : ∃ x, readNatField? tags m' (.ptr dw.stBid 0) "internal_state" "good_match" = some x)
    (hnm : ∃ x, readIntField? tags m' (.ptr dw.stBid 0) "internal_state" "nice_match" = some x)
    (hprv : ∀ wsize, readNatField? tags m (.ptr dw.stBid 0) "internal_state" "w_size" = some wsize →
      HeapRwBlock m' dw.prevBid (2 * wsize) 2 ∧
      (∀ pblk, m'.blocks dw.prevBid = some pblk → pblk.baseAddr.toNat % 2 = 0) ∧
      NonPtrBytes m' dw.prevBid (2 * wsize))
    (hhd : ∀ wsize hsize, readNatField? tags m (.ptr dw.stBid 0) "internal_state" "w_size" = some wsize →
      readNatField? tags m (.ptr dw.stBid 0) "internal_state" "hash_size" = some hsize →
      ∃ hblk, m'.blocks dw.headBid = some hblk ∧ hblk.kind = .heap ∧ hblk.perm = .rw ∧
        2 * hsize ≤ hblk.size ∧ 2 ≤ hblk.align ∧ hblk.baseAddr.toNat % 2 = 0 ∧
        (∀ i < hsize, ∃ hv : BitVec 16,
          Sem.readVal tags m' dw.headBid (Int64.ofNat (2 * i)) (.int .u16) = some (.int .u16 hv) ∧
          hv.toNat < 2 * wsize))
    (hchain : ∀ level matches_ wsize hsize strstart insert,
      readIntField? tags m' (.ptr dw.stBid 0) "internal_state" "level" = some level →
      readNatField? tags m' (.ptr dw.stBid 0) "internal_state" "matches" = some matches_ →
      readNatField? tags m' (.ptr dw.stBid 0) "internal_state" "w_size" = some wsize →
      readNatField? tags m' (.ptr dw.stBid 0) "internal_state" "hash_size" = some hsize →
      readNatField? tags m' (.ptr dw.stBid 0) "internal_state" "strstart" = some strstart →
      readNatField? tags m' (.ptr dw.stBid 0) "internal_state" "insert" = some insert →
      ((level ≠ 0 ∨ matches_ = 0) →
        ValidPrevChain tags m' dw.headBid dw.prevBid hsize wsize strstart) ∧
      (level = 0 ∧ matches_ = 1 →
        SlidOnceValid tags m' dw.headBid dw.prevBid hsize wsize strstart insert))
    (hmatch : ∀ matchLen matchAvail lookahead level strategy lastFlush blockStart strstart insert,
      readNatField? tags m' (.ptr dw.stBid 0) "internal_state" "match_length" = some matchLen →
      readIntField? tags m' (.ptr dw.stBid 0) "internal_state" "match_available" = some matchAvail →
      readNatField? tags m' (.ptr dw.stBid 0) "internal_state" "lookahead" = some lookahead →
      readIntField? tags m' (.ptr dw.stBid 0) "internal_state" "level" = some level →
      readIntField? tags m' (.ptr dw.stBid 0) "internal_state" "strategy" = some strategy →
      readIntField? tags m' (.ptr dw.stBid 0) "internal_state" "last_flush" = some lastFlush →
      readIntField? tags m' (.ptr dw.stBid 0) "internal_state" "block_start" = some blockStart →
      readNatField? tags m' (.ptr dw.stBid 0) "internal_state" "strstart" = some strstart →
      readNatField? tags m' (.ptr dw.stBid 0) "internal_state" "insert" = some insert →
      (3 ≤ matchLen → matchAvail = 1 ∧ matchLen ≤ lookahead + 1) ∧
      (matchAvail = 1 →
        4 ≤ level ∧ strategy ≠ 2 ∧ strategy ≠ 3 ∧ lastFlush ≠ -2 ∧ blockStart ≤ (strstart : Int)) ∧
      (3 ≤ lookahead → insert = 0))
    (hstrict : DeflateStrictHeadExtra tags m' dw)
    (hidle : DeflateIdleLookExtra tags m' dw) :
    DeflateStateInv tags gEnv m' strmPtr dw := by
  have hn : ∀ fld, fld ∉ dapW →
      readNatField? tags m' (.ptr dw.stBid 0) "internal_state" fld =
        readNatField? tags m (.ptr dw.stBid 0) "internal_state" fld := by
    intro fld hf; unfold readNatField?; rw [hrf fld hf]
  have hi : ∀ fld, fld ∉ dapW →
      readIntField? tags m' (.ptr dw.stBid 0) "internal_state" fld =
        readIntField? tags m (.ptr dw.stBid 0) "internal_state" fld := by
    intro fld hf; unfold readIntField?; rw [hrf fld hf]
  have hstb : ∃ blk, m.blocks dw.stBid = some blk := by
    obtain ⟨blk, hb, _⟩ := h.1.2.1; exact ⟨blk, hb⟩
  have hR : ∀ (n : Nat) ty, 212 ≤ n → n + sizeofTy tags ty ≤ 5881 →
      Sem.readVal tags m' dw.stBid (Int64.ofNat n) ty = Sem.readVal tags m dw.stBid (Int64.ofNat n) ty :=
    fun n ty h1 h2 => hmid.readVal hstb n ty h1 h2
  have hszp : ∀ t : CTy, sizeofTy tags (.ptr t) = 8 := fun t => sizeofTy_ptr tags t
  rcases h with ⟨hcore, hbase, _, _⟩
  rcases hcore with ⟨hnd, _hhst, hs1, hs2, hs3, hop, had, hstrm_f, hstat, hwrap, hgz0, hsc,
    hw, hpbuf, hdesc, htr, hlt, hdt, hblt, hblc, hdep, _, hsym⟩
  refine ⟨⟨hnd, hheap, hstrm.1.trans hs1, hstrm.2.1.trans hs2, hstrm.2.2.1.trans hs3,
    by rw [hstrm.2.2.2.1]; exact hop, by rw [hstrm.2.2.2.2]; exact had,
    (hrf "strm" (by decide)).trans hstrm_f,
    by rw [hi "status" (by decide)]; exact hstat,
    by rw [hi "wrap" (by decide), hi "status" (by decide)]; exact hwrap,
    by rw [hrf "gzhead" (by decide)]; exact hgz0,
    ?_, ?_, ?_, ?_, ?_,
    fun i hi' => by
      rw [hR _ _ (by omega) (by rw [hsz2]; omega), hR _ _ (by omega) (by rw [hsz2]; omega)]; exact hlt i hi',
    fun i hi' => by
      rw [hR _ _ (by omega) (by rw [hsz2]; omega), hR _ _ (by omega) (by rw [hsz2]; omega)]; exact hdt i hi',
    fun i hi' => by
      rw [hR _ _ (by omega) (by rw [hsz2]; omega), hR _ _ (by omega) (by rw [hsz2]; omega)]; exact hblt i hi',
    fun i hi' => by rw [hR _ _ (by omega) (by rw [hsz2]; omega)]; exact hblc i hi',
    fun i hi' => by rw [hR _ _ (by omega) (by rw [hsz1]; omega)]; exact hdep i hi',
    hchain, ?_⟩, ?_, hstrict, hidle⟩
  · rcases hsc with ⟨a1, a2, a3, _, _, r1, r2, e1, r3, _, _, _, _, _, _⟩
    obtain ⟨lv, rlv, l1, l2⟩ := hlv
    obtain ⟨sg, rsg, s1, s2⟩ := hsg
    exact ⟨a1, a2, a3, lv, sg, (hn "gzindex" (by decide)).trans r1, (hn "method" (by decide)).trans r2, e1,
      (hi "last_flush" (by decide)).trans r3, rlv, l1, l2, rsg, s1, s2⟩
  · rcases hw with ⟨wb, ws, wm, wz, r1, r2, r3, r4, b1, b2, b3, b4, b5,
      r5, hwh, r6, _, _, _, hhash, hpos⟩
    obtain ⟨hpb', hpba', hpnp'⟩ := hprv ws r2
    refine ⟨wb, ws, wm, wz,
      (hn "w_bits" (by decide)).trans r1, (hn "w_size" (by decide)).trans r2,
      (hn "w_mask" (by decide)).trans r3, (hn "window_size" (by decide)).trans r4,
      b1, b2, b3, b4, b5, (hrf "window" (by decide)).trans r5, hwh.congr_blocks hwin,
      (hrf "prev" (by decide)).trans r6, hpb', hpba', hpnp', ?_, ?_⟩
    · rcases hhash with ⟨ih, hb, hs, hm, hsh, _, f1, f2, f3, f4, f5, g1, g2, g3, g4, g5, g6, g7,
        f6, _, _, _, _, _, _, _⟩
      obtain ⟨hblk', hmb', k1, k2, k3, k4, k5, hrd'⟩ := hhd ws hs r2 f3
      exact ⟨ih, hb, hs, hm, hsh, hblk',
        (hn "ins_h" (by decide)).trans f1, (hn "hash_bits" (by decide)).trans f2,
        (hn "hash_size" (by decide)).trans f3, (hn "hash_mask" (by decide)).trans f4,
        (hn "hash_shift" (by decide)).trans f5,
        g1, g2, g3, g4, g5, g6, g7,
        (hrf "head" (by decide)).trans f6, hmb', k1, k2, k3, k4, k5, hrd'⟩
    · rcases hpos with ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, _, p15, wblk1,
        q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15,
        c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, _, c12, hmwb1, hbytes1⟩
      obtain ⟨mc', hmc'⟩ := hmc
      obtain ⟨ml', hml'⟩ := hml
      obtain ⟨gm', hgm'⟩ := hgm
      obtain ⟨nm', hnm'⟩ := hnm
      obtain ⟨sl', hsl', hsl01⟩ := hsl
      exact ⟨p1, p2, p3, p4, p5, p6, p7, p8, mc', ml', gm', nm', p13, sl', p15, wblk1,
        (hi "block_start" (by decide)).trans q1, (hn "match_length" (by decide)).trans q2,
        (hn "prev_match" (by decide)).trans q3, (hi "match_available" (by decide)).trans q4,
        (hn "strstart" (by decide)).trans q5, (hn "match_start" (by decide)).trans q6,
        (hn "lookahead" (by decide)).trans q7, (hn "prev_length" (by decide)).trans q8,
        hmc', hml', hgm', hnm',
        (hn "insert" (by decide)).trans q13, hsl',
        (hn "high_water" (by decide)).trans q15,
        c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, hsl01, c12, hwin ▸ hmwb1, hbytes1⟩
  · rcases hpbuf with ⟨lb, pbs, poo, pend, sn, se, ol, sl, _, bb, bv, bu, pblk,
      r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, _, r12, r13, r14,
      k1, k2, k3, k4, k5, k6, k7, k8, k9, k10, k11, k12, hmpb, rest⟩
    obtain ⟨mt', hmt'⟩ := hmt
    exact ⟨lb, pbs, poo, pend, sn, se, ol, sl, mt', bb, bv, bu, pblk,
      (hn "lit_bufsize" (by decide)).trans r1, (hn "pending_buf_size" (by decide)).trans r2,
      (hrf "pending_buf" (by decide)).trans r3, (hrf "pending_out" (by decide)).trans r4,
      (hn "pending" (by decide)).trans r5, (hrf "sym_buf" (by decide)).trans r6,
      (hn "sym_next" (by decide)).trans r7, (hn "sym_end" (by decide)).trans r8,
      (hn "opt_len" (by decide)).trans r9, (hn "static_len" (by decide)).trans r10,
      hmt', (hn "bi_buf" (by decide)).trans r12,
      (hi "bi_valid" (by decide)).trans r13, (hi "bi_used" (by decide)).trans r14,
      k1, k2, k3, k4, k5, k6, k7, k8, k9, k10, k11, k12, hpbf ▸ hmpb, rest⟩
  · rcases hdesc with ⟨b1, b2, b3, g1, g2, g3, d1, d2, d3, d4, d5, d6⟩
    exact ⟨b1, b2, b3, g1, g2, g3,
      (hR 2904 _ (by omega) (by rw [hszp]; omega)).trans d1, (hR 2920 _ (by omega) (by rw [hszp]; omega)).trans d2,
      (hR 2928 _ (by omega) (by rw [hszp]; omega)).trans d3, (hR 2944 _ (by omega) (by rw [hszp]; omega)).trans d4,
      (hR 2952 _ (by omega) (by rw [hszp]; omega)).trans d5, (hR 2968 _ (by omega) (by rw [hszp]; omega)).trans d6⟩
  · rcases htr with ⟨a1, a2, a3, a4, a5, v1, v2, v3, r1, r2, k1, k2, k3, k4⟩
    exact ⟨a1, a2, a3, a4, a5,
      (hR 2912 _ (by omega) (by rw [hsz4]; omega)).trans v1, (hR 2936 _ (by omega) (by rw [hsz4]; omega)).trans v2,
      (hR 2960 _ (by omega) (by rw [hsz4]; omega)).trans v3,
      (hi "heap_len" (by decide)).trans r1, (hi "heap_max" (by decide)).trans r2, k1, k2, k3, k4⟩
  · rcases hsym with ⟨litBuf, symNext, optLen, staticLen, pblk, h1, h2, h3, h4, hp, ho, hs, hm, hd, hlt', hdt', hblt'⟩
    exact ⟨litBuf, symNext, optLen, staticLen, pblk,
      (hn "lit_bufsize" (by decide)).trans h1, (hn "sym_next" (by decide)).trans h2,
      (hn "opt_len" (by decide)).trans h3, (hn "static_len" (by decide)).trans h4,
      hpbf ▸ hp, ho, hs, hm, hd,
      fun i hi' => by rw [hR _ _ (by omega) (by rw [hsz2]; omega)]; exact hlt' i hi',
      fun i hi' => by rw [hR _ _ (by omega) (by rw [hsz2]; omega)]; exact hdt' i hi',
      fun i hi' => by rw [hR _ _ (by omega) (by rw [hsz2]; omega)]; exact hblt' i hi'⟩
  · rcases hbase with ⟨hbi, hgzst, _⟩
    refine ⟨fun st bv h1 h2 => ?_, fun hnull st h1 => ?_, hmatch⟩
    · rw [hi "status" (by decide)] at h1; rw [hi "bi_valid" (by decide)] at h2; exact hbi st bv h1 h2
    · rw [hi "status" (by decide)] at h1; rw [hrf "gzhead" (by decide)] at hnull; exact hgzst hnull st h1

end Zlib.Proof.DeflateApiParams

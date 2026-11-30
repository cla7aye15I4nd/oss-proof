import Zlib.Proof.Deflate.Api.Base

/-!
# Deflate `internal_state` Low-Field Update Helpers (`Zlib.Proof.DeflateApiInv`)

1. `HiBytesEq` framing of `internal_state` bytes at offsets `≥ 212`.
2. `DeflateStateInv.preserve_lo`: `DeflateStateInv` is preserved when only the low scalar fields
   `gzhead`, `good_match`, `max_lazy_match`, `nice_match`, `max_chain_length` of `internal_state` change.
3. `ZlibInv.mut_deflate_state`: `ZlibInv` update when only the `internal_state` block of one live
   deflate stream is mutated.
-/

namespace Zlib.Proof.DeflateApi

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate Zlib.Proof

set_option maxRecDepth 200000
set_option maxHeartbeats 800000

/-! ## 1. High-Byte Framing -/

def HiBytesEq (m m' : Mem) (b : BlockId) (lo : Nat) : Prop :=
  ∀ blk, m.blocks b = some blk → ∃ blk', m'.blocks b = some blk' ∧ BlockMetaEq blk blk' ∧
    ∀ i, lo ≤ i → blk'.bytes i = blk.bytes i

theorem HiBytesEq.readVal {tags : TypeEnv} {m m' : Mem} {b : BlockId} {lo : Nat}
    (h : HiBytesEq m m' b lo) (hb : ∃ blk, m.blocks b = some blk) (n : Nat)
    (hlo : lo ≤ n) (hlt : n < 2 ^ 63) (ty : CTy) :
    Sem.readVal tags m' b (Int64.ofNat n) ty = Sem.readVal tags m b (Int64.ofNat n) ty := by
  obtain ⟨blk, hblk⟩ := hb
  obtain ⟨blk', hblk', hmeta, hbytes⟩ := h blk hblk
  have hnat : (Int64.ofNat n).toInt.toNat = n := by
    rw [int64_ofNat_toInt_dw hlt, Int.toNat_natCast]
  refine readVal_eq_of_bytes_agree_dw hblk hblk' hmeta.1 hmeta.2.2.2.2 fun i _ => ?_
  rw [hnat]; exact hbytes _ (by omega)

/-- The five low fields that `deflateSetHeader` / `deflateTune` may write. -/
def loFields : List String :=
  ["gzhead", "good_match", "max_lazy_match", "nice_match", "max_chain_length"]

/-- `StBytesOutside` with only `loFields` written implies `HiBytesEq` above offset `212`. -/
theorem stBytesOutside_hi {tags : TypeEnv} {mInit m : Mem} {b : BlockId} {written : List String}
    (hok : StructLayoutOK tags internalStateSchema)
    (hout : StBytesOutside mInit m b 0 internalStateSchema written)
    (hw : ∀ f ∈ written, f ∈ loFields)
    (hsome : ∀ blk, mInit.blocks b = some blk → ∃ blk', m.blocks b = some blk') :
    HiBytesEq mInit m b 212 := by
  intro blk hblk
  obtain ⟨blk', hblk'⟩ := hsome blk hblk
  obtain ⟨hmeta, hbytes⟩ := hout blk blk' hblk hblk'
  refine ⟨blk', hblk', hmeta, fun i hi => hbytes i fun f hf hmem => ?_⟩
  have hfeq := hok.field?_of_mem hf
  have h0 : (0 : Int64).toInt.toNat = 0 := by decide
  rw [h0, Nat.zero_add]
  have hl := hw f.name hmem
  simp only [loFields, List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with hn | hn | hn | hn | hn <;> rw [hn] at hfeq
  · have hfd : internalStateSchema.field? "gzhead" =
        some ⟨"gzhead", 56, .typedef "gz_headerp" (.ptr (.typedef "gz_header" (.structTy "gz_header_s"))), 8, 8⟩ := by
      deflate_schema_field_tac
    rw [hfd] at hfeq; injection hfeq with hfq; subst hfq; dsimp only; omega
  · have hfd : internalStateSchema.field? "good_match" = some ⟨"good_match", 204, .typedef "uInt" (.int .u32), 4, 4⟩ := by
      deflate_schema_field_tac
    rw [hfd] at hfeq; injection hfeq with hfq; subst hfq; dsimp only; omega
  · have hfd : internalStateSchema.field? "max_lazy_match" = some ⟨"max_lazy_match", 192, .typedef "uInt" (.int .u32), 4, 4⟩ := by
      deflate_schema_field_tac
    rw [hfd] at hfeq; injection hfeq with hfq; subst hfq; dsimp only; omega
  · have hfd : internalStateSchema.field? "nice_match" = some ⟨"nice_match", 208, .int .i32, 4, 4⟩ := by
      deflate_schema_field_tac
    rw [hfd] at hfeq; injection hfeq with hfq; subst hfq; dsimp only; omega
  · have hfd : internalStateSchema.field? "max_chain_length" = some ⟨"max_chain_length", 188, .typedef "uInt" (.int .u32), 4, 4⟩ := by
      deflate_schema_field_tac
    rw [hfd] at hfeq; injection hfeq with hfq; subst hfq; dsimp only; omega

/-! ## 2. `DeflateStateInv` Preservation for Low-Field Updates -/

theorem DeflateStateInv.preserve_lo {tags : TypeEnv} {gEnv : Env} {m m' : Mem}
    {strmPtr : Val} {dw : DeflateWitness}
    (h : DeflateStateInv tags gEnv m strmPtr dw)
    (hwin : m'.blocks dw.winBid = m.blocks dw.winBid)
    (hprv : m'.blocks dw.prevBid = m.blocks dw.prevBid)
    (hhd : m'.blocks dw.headBid = m.blocks dw.headBid)
    (hpbf : m'.blocks dw.pbufBid = m.blocks dw.pbufBid)
    (hstrm :
      readField? tags m' strmPtr "z_stream_s" "state" = readField? tags m strmPtr "z_stream_s" "state" ∧
      readField? tags m' strmPtr "z_stream_s" "zalloc" = readField? tags m strmPtr "z_stream_s" "zalloc" ∧
      readField? tags m' strmPtr "z_stream_s" "zfree" = readField? tags m strmPtr "z_stream_s" "zfree" ∧
      readField? tags m' strmPtr "z_stream_s" "opaque" = readField? tags m strmPtr "z_stream_s" "opaque" ∧
      readNatField? tags m' strmPtr "z_stream_s" "adler" = readNatField? tags m strmPtr "z_stream_s" "adler")
    (hheap : HeapRwBlock m' dw.stBid 5968 8)
    (hhi : HiBytesEq m m' dw.stBid 212)
    (hrf : ∀ fld, fld ∉ loFields →
      readField? tags m' (.ptr dw.stBid 0) "internal_state" fld =
        readField? tags m (.ptr dw.stBid 0) "internal_state" fld)
    (hgz : ∃ gzhd, readField? tags m' (.ptr dw.stBid 0) "internal_state" "gzhead" = some gzhd ∧
      (gzhd = .null ∨ ∃ hb hoff, gzhd = .ptr hb hoff))
    (hgzst : readField? tags m' (.ptr dw.stBid 0) "internal_state" "gzhead" = some .null →
      ∀ status, readIntField? tags m (.ptr dw.stBid 0) "internal_state" "status" = some status →
        status ∉ ([69, 73, 91, 103] : List Int))
    (hmc : ∃ x, readNatField? tags m' (.ptr dw.stBid 0) "internal_state" "max_chain_length" = some x)
    (hml : ∃ x, readNatField? tags m' (.ptr dw.stBid 0) "internal_state" "max_lazy_match" = some x)
    (hgm : ∃ x, readNatField? tags m' (.ptr dw.stBid 0) "internal_state" "good_match" = some x)
    (hnm : ∃ x, readIntField? tags m' (.ptr dw.stBid 0) "internal_state" "nice_match" = some x) :
    DeflateStateInv tags gEnv m' strmPtr dw := by
  have hn : ∀ fld, fld ∉ loFields →
      readNatField? tags m' (.ptr dw.stBid 0) "internal_state" fld =
        readNatField? tags m (.ptr dw.stBid 0) "internal_state" fld := by
    intro fld hf; unfold readNatField?; rw [hrf fld hf]
  have hi : ∀ fld, fld ∉ loFields →
      readIntField? tags m' (.ptr dw.stBid 0) "internal_state" fld =
        readIntField? tags m (.ptr dw.stBid 0) "internal_state" fld := by
    intro fld hf; unfold readIntField?; rw [hrf fld hf]
  have hstb : ∃ blk, m.blocks dw.stBid = some blk := by
    obtain ⟨blk, hb, _⟩ := h.1.2.1; exact ⟨blk, hb⟩
  have hR : ∀ (n : Nat), 212 ≤ n → n < 2 ^ 63 → ∀ ty,
      Sem.readVal tags m' dw.stBid (Int64.ofNat n) ty = Sem.readVal tags m dw.stBid (Int64.ofNat n) ty :=
    fun n h1 h2 ty => hhi.readVal hstb n h1 h2 ty
  rcases h with ⟨hcore, hbase, hstrict, hidle⟩
  rcases hcore with ⟨hnd, _hhst, hs1, hs2, hs3, hop, had, hstrm_f, hstat, hwrap, _hgz0, hsc,
    hw, hpbuf, hdesc, htr, hlt, hdt, hblt, hblc, hdep, hchain, hsym⟩
  refine ⟨⟨hnd, hheap, hstrm.1.trans hs1, hstrm.2.1.trans hs2, hstrm.2.2.1.trans hs3,
    by rw [hstrm.2.2.2.1]; exact hop, by rw [hstrm.2.2.2.2]; exact had,
    (hrf "strm" (by decide)).trans hstrm_f,
    by rw [hi "status" (by decide)]; exact hstat,
    by rw [hi "wrap" (by decide), hi "status" (by decide)]; exact hwrap,
    hgz,
    ?_, ?_, ?_, ?_, ?_,
    fun i hi' => by rw [hR _ (by omega) (by omega), hR _ (by omega) (by omega)]; exact hlt i hi',
    fun i hi' => by rw [hR _ (by omega) (by omega), hR _ (by omega) (by omega)]; exact hdt i hi',
    fun i hi' => by rw [hR _ (by omega) (by omega), hR _ (by omega) (by omega)]; exact hblt i hi',
    fun i hi' => by rw [hR _ (by omega) (by omega)]; exact hblc i hi',
    fun i hi' => by rw [hR _ (by omega) (by omega)]; exact hdep i hi',
    ?_, ?_⟩, ?_, ?_, ?_⟩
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
      obtain ⟨mc', hmc'⟩ := hmc
      obtain ⟨ml', hml'⟩ := hml
      obtain ⟨gm', hgm'⟩ := hgm
      obtain ⟨nm', hnm'⟩ := hnm
      exact ⟨p1, p2, p3, p4, p5, p6, p7, p8, mc', ml', gm', nm', p13, p14, p15, wblk1,
        (hi "block_start" (by decide)).trans q1, (hn "match_length" (by decide)).trans q2,
        (hn "prev_match" (by decide)).trans q3, (hi "match_available" (by decide)).trans q4,
        (hn "strstart" (by decide)).trans q5, (hn "match_start" (by decide)).trans q6,
        (hn "lookahead" (by decide)).trans q7, (hn "prev_length" (by decide)).trans q8,
        hmc', hml', hgm', hnm',
        (hn "insert" (by decide)).trans q13, (hi "slid" (by decide)).trans q14,
        (hn "high_water" (by decide)).trans q15,
        c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, hwin ▸ hmwb1, hbytes1⟩
  · rcases hpbuf with ⟨lb, pbs, poo, pend, sn, se, ol, sl, mt, bb, bv, bu, pblk,
      r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14,
      k1, k2, k3, k4, k5, k6, k7, k8, k9, k10, k11, k12, hmpb, rest⟩
    exact ⟨lb, pbs, poo, pend, sn, se, ol, sl, mt, bb, bv, bu, pblk,
      (hn "lit_bufsize" (by decide)).trans r1, (hn "pending_buf_size" (by decide)).trans r2,
      (hrf "pending_buf" (by decide)).trans r3, (hrf "pending_out" (by decide)).trans r4,
      (hn "pending" (by decide)).trans r5, (hrf "sym_buf" (by decide)).trans r6,
      (hn "sym_next" (by decide)).trans r7, (hn "sym_end" (by decide)).trans r8,
      (hn "opt_len" (by decide)).trans r9, (hn "static_len" (by decide)).trans r10,
      (hn "matches" (by decide)).trans r11, (hn "bi_buf" (by decide)).trans r12,
      (hi "bi_valid" (by decide)).trans r13, (hi "bi_used" (by decide)).trans r14,
      k1, k2, k3, k4, k5, k6, k7, k8, k9, k10, k11, k12, hpbf ▸ hmpb, rest⟩
  · rcases hdesc with ⟨b1, b2, b3, g1, g2, g3, d1, d2, d3, d4, d5, d6⟩
    exact ⟨b1, b2, b3, g1, g2, g3,
      (hR 2904 (by omega) (by omega) _).trans d1, (hR 2920 (by omega) (by omega) _).trans d2,
      (hR 2928 (by omega) (by omega) _).trans d3, (hR 2944 (by omega) (by omega) _).trans d4,
      (hR 2952 (by omega) (by omega) _).trans d5, (hR 2968 (by omega) (by omega) _).trans d6⟩
  · rcases htr with ⟨a1, a2, a3, a4, a5, v1, v2, v3, r1, r2, k1, k2, k3, k4⟩
    exact ⟨a1, a2, a3, a4, a5,
      (hR 2912 (by omega) (by omega) _).trans v1, (hR 2936 (by omega) (by omega) _).trans v2,
      (hR 2960 (by omega) (by omega) _).trans v3,
      (hi "heap_len" (by decide)).trans r1, (hi "heap_max" (by decide)).trans r2, k1, k2, k3, k4⟩
  · intro lv mt ws hs ss ins f1 f2 f4 f5 f6 f7
    rw [hi "level" (by decide)] at f1; rw [hn "matches" (by decide)] at f2
    rw [hn "w_size" (by decide)] at f4; rw [hn "hash_size" (by decide)] at f5
    rw [hn "strstart" (by decide)] at f6; rw [hn "insert" (by decide)] at f7
    obtain ⟨c2, c3⟩ := hchain lv mt ws hs ss ins f1 f2 f4 f5 f6 f7
    exact ⟨fun ho => (c2 ho).congr_blocks hhd hprv, fun ha => (c3 ha).congr_blocks hhd hprv⟩
  · rcases hsym with ⟨litBuf, symNext, optLen, staticLen, pblk, h1, h2, h3, h4, hp, ho, hs, hm, hd, hlt', hdt', hblt'⟩
    exact ⟨litBuf, symNext, optLen, staticLen, pblk,
      (hn "lit_bufsize" (by decide)).trans h1, (hn "sym_next" (by decide)).trans h2,
      (hn "opt_len" (by decide)).trans h3, (hn "static_len" (by decide)).trans h4,
      hpbf ▸ hp, ho, hs, hm, hd,
      fun i hi' => by rw [hR _ (by omega) (by omega)]; exact hlt' i hi',
      fun i hi' => by rw [hR _ (by omega) (by omega)]; exact hdt' i hi',
      fun i hi' => by rw [hR _ (by omega) (by omega)]; exact hblt' i hi'⟩
  · rcases hbase with ⟨hbi, _, hmatch⟩
    refine ⟨fun st bv h1 h2 => ?_, fun hnull st h1 => ?_, ?_⟩
    · rw [hi "status" (by decide)] at h1; rw [hi "bi_valid" (by decide)] at h2; exact hbi st bv h1 h2
    · rw [hi "status" (by decide)] at h1; exact hgzst hnull st h1
    · intro ml ma lk lv sg lf bs ss ins f1 f2 f3 f4 f5 f6 f7 f8 f9
      rw [hn "match_length" (by decide)] at f1; rw [hi "match_available" (by decide)] at f2
      rw [hn "lookahead" (by decide)] at f3; rw [hi "level" (by decide)] at f4
      rw [hi "strategy" (by decide)] at f5; rw [hi "last_flush" (by decide)] at f6
      rw [hi "block_start" (by decide)] at f7; rw [hn "strstart" (by decide)] at f8
      rw [hn "insert" (by decide)] at f9
      exact hmatch ml ma lk lv sg lf bs ss ins f1 f2 f3 f4 f5 f6 f7 f8 f9
  · refine ⟨?_, DeflateHeadHorizon.of_fields (fun fld hf => hrf fld (by
      simp only [loFields, List.mem_cons, List.not_mem_nil, or_false] at hf ⊢
      rcases hf with rfl | rfl | rfl | rfl | rfl | rfl <;> decide)) hhd hstrict.2⟩
    intro lv mt hs ws ss ins f1 f2 f3 f4 f5 f6
    rw [hi "level" (by decide)] at f1; rw [hn "matches" (by decide)] at f2
    rw [hn "hash_size" (by decide)] at f3; rw [hn "w_size" (by decide)] at f4
    rw [hn "strstart" (by decide)] at f5; rw [hn "insert" (by decide)] at f6
    obtain ⟨hh1, hh2⟩ := hstrict.1 lv mt hs ws ss ins f1 f2 f3 f4 f5 f6
    refine ⟨fun ho i hi' => ?_, fun ha => (hh2 ha).congr_blocks hhd hprv⟩
    obtain ⟨hv, hrv, hlt2⟩ := hh1 ho i hi'
    exact ⟨hv, by rw [readVal_eq_of_blocks_eq tags hhd]; exact hrv, hlt2⟩
  · intro lk lv lf bs ss f1 f2 f3 f4 f5
    rw [hn "lookahead" (by decide)] at f1; rw [hi "level" (by decide)] at f2
    rw [hi "last_flush" (by decide)] at f3; rw [hi "block_start" (by decide)] at f4
    rw [hn "strstart" (by decide)] at f5
    exact hidle lk lv lf bs ss f1 f2 f3 f4 f5

/-! ## 3. `ZlibInv` Update for One Deflate Stream's `internal_state` Block -/

private theorem nodup_append_disj_da {α : Type _} {l₁ l₂ : List α}
    (h : (l₁ ++ l₂).Nodup) : l₁.Nodup ∧ l₂.Nodup ∧ ∀ x, x ∈ l₁ → x ∉ l₂ := by
  induction l₁ with
  | nil => simp_all
  | cons a t ih =>
    simp only [List.cons_append, List.nodup_cons, List.mem_append, not_or] at h
    rcases h with ⟨⟨hna1, hna2⟩, htail⟩
    obtain ⟨ht1, ht2, hdisj⟩ := ih htail
    refine ⟨List.nodup_cons.mpr ⟨hna1, ht1⟩, ht2, fun x hx => ?_⟩
    rcases List.mem_cons.mp hx with rfl | hxt
    · exact hna2
    · exact hdisj x hxt

private theorem eq_of_nodup_map_fst_da {α β : Type _} {l : List (α × β)}
    (hnd : (l.map Prod.fst).Nodup) {p1 p2 : α × β}
    (h1 : p1 ∈ l) (h2 : p2 ∈ l) (heq : p1.1 = p2.1) : p1 = p2 := by
  induction l with
  | nil => cases h1
  | cons hd tl ih =>
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnd
    rcases List.mem_cons.mp h1 with rfl | h1t <;> rcases List.mem_cons.mp h2 with rfl | h2t
    · rfl
    · exact False.elim (hnd.1 ⟨p2, h2t, heq.symm⟩)
    · exact False.elim (hnd.1 ⟨p1, h1t, heq⟩)
    · exact ih hnd.2 h1t h2t

private theorem flat_disj_da {streamWits : List (BlockId × StreamWit)} {q p : BlockId × StreamWit}
    (hnd_sflat : (streamWits.flatMap (fun p => p.2.ownedList)).Nodup)
    (hq : q ∈ streamWits) (hp : p ∈ streamWits) (hne : p ≠ q) :
    ∀ y ∈ p.2.ownedList, y ∉ q.2.ownedList := by
  induction streamWits with
  | nil => cases hp
  | cons hd tl ih =>
    rw [List.flatMap_cons] at hnd_sflat
    obtain ⟨_, hnd_tl, hd_disj⟩ := nodup_append_disj_da hnd_sflat
    rcases List.mem_cons.mp hp with rfl | hpt <;> rcases List.mem_cons.mp hq with h0hd | h0tl
    · exact False.elim (hne h0hd.symm)
    · intro y hy hyq; exact hd_disj y hy (List.mem_flatMap.mpr ⟨q, h0tl, hyq⟩)
    · subst h0hd; intro y hy hyq; exact hd_disj y hyq (List.mem_flatMap.mpr ⟨p, hpt, hy⟩)
    · exact ih hnd_tl h0tl hpt

private theorem stream_ne_errno_da {prog : Prog} {gEnv : Env} {m0 m : Mem} {os0 os : OSState}
    {v : ClientView} {owned : BlockSet} {p : BlockId × StreamWit}
    (hInv : ZlibInv prog gEnv m0 os0 v owned m os)
    (hp_inv : StreamStateInv prog.tags gEnv m p.1 p.2.kind p.2) : p.1 ≠ os.errnoBlk := by
  rcases p with ⟨pb, pw⟩
  dsimp only at hp_inv ⊢
  intro heq; subst heq
  have hst_f := hp_inv.state_eq
  obtain ⟨eblk, heb, hesz, _, _, _⟩ := hInv.toBaseInv.errnoValid
  unfold readField? at hst_f
  rw [hInv.2.1.prog_tags_eq, fieldLayout_z_stream_s_state, ← hInv.2.1.prog_tags_eq] at hst_f
  unfold Sem.readVal Mem.readBytes at hst_f
  have hbad : Mem.inBounds eblk 56 8 = false := by simp [Mem.inBounds, hesz]
  cases ha : Mem.isAligned eblk 56 8 <;>
    simp [ha, CTy.unqual, heb, hbad, guard, failure, Alternative.failure, bind, Option.bind] at hst_f

/-- `ZlibInv` preservation when only the `internal_state` block `dw.stBid` of the live deflate stream
`(sb, .deflate)` changes and `DeflateStateInv` is re-established. Covers `deflateSetHeader`,
`deflateTune`. -/
theorem ZlibInv.mut_deflate_state
    {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {v : ClientView} {owned : BlockSet} {m m' : Mem} {os : OSState}
    {sb : BlockId} {dw : DeflateWitness}
    (hInv : ZlibInv prog gEnv m0 os0 v owned m os)
    (hhas : (sb, .deflate) ∈ v.streams)
    (hdw : DeflateStateInv prog.tags gEnv m (.ptr sb 0) dw)
    (hdw' : DeflateStateInv prog.tags gEnv m' (.ptr sb 0) dw)
    (hslk : DeflateRestSlack prog.tags m dw → DeflateRestSlack prog.tags m' dw)
    (heff : LocalEffect m m' os os [] (fun b => b = dw.stBid) (fun _ => False) (fun _ => False)) :
    ZlibInv prog gEnv m0 os0 v owned m' os := by
  obtain ⟨streamWits, gzWits, sw0, hms, hmg, hnd_v, hnd_all, hown, hst, hgz,
    hsw0_mem, hsw0_kind, hsw0_inv, hsb_not_own, hsw0_own, hsw0_fresh⟩ := hInv.lookup_stream hhas
  have hnd_sw_fst : (streamWits.map Prod.fst).Nodup := by
    have heq : streamWits.map Prod.fst = v.streams.map Prod.fst := by rw [← hms, List.map_map]; rfl
    rw [heq]; exact hnd_v
  obtain ⟨hnd_sflat, _, hdisj_sg⟩ := nodup_append_disj_da hnd_all
  have hsw0_eq : sw0 = .deflate dw := by
    cases sw0 with
    | inflate _ | inflateBack _ => cases hsw0_kind
    | deflate dw0 =>
      have hdw0 : DeflateStateInv prog.tags gEnv m (.ptr sb 0) dw0 := hsw0_inv.1
      have hst_eq : dw0.stBid = dw.stBid := by
        have e := hdw0.1.2.2.1.symm.trans hdw.1.2.2.1
        injection e with e1; injection e1
      rw [DeflateWitness.unique_of_alloc hst_eq hdw0.1.toAllocInv hdw.1.toAllocInv]
  subst hsw0_eq
  have hst_own : owned dw.stBid := hsw0_own dw.stBid (by simp [StreamWit.ownedList, DeflateWitness.ownedList])
  have hm0_ok : ∀ b, (m0.blocks b).isSome = true → b ≠ os0.errnoBlk →
      ¬ TouchesBlock [] b ∧ ¬ (b = dw.stBid) ∧ ¬ False := by
    intro b hm0b _
    refine ⟨touchesBlock_nil b, fun hb => ?_, id⟩
    subst hb
    have hf := (hsw0_fresh dw.stBid (by simp [StreamWit.ownedList, DeflateWitness.ownedList])).1
    cases h0 : m0.blocks dw.stBid <;> simp [h0] at hm0b hf
  have hroG : ∀ b blk, m.blocks b = some blk → blk.kind = .global → blk.perm = .ro →
      m'.blocks b = m.blocks b := by
    intro b blk hbm hgl _
    have hnm : ¬ b = dw.stBid := by
      rintro rfl
      obtain ⟨_, hhb, hhk, _⟩ := DeflateStateInv.owned_heap hdw dw.stBid (by simp [DeflateWitness.ownedList])
      rw [hbm] at hhb; cases hhb; rw [hgl] at hhk; cases hhk
    exact heff.2.2.1 b (by simp [hbm]) (touchesBlock_nil b) hnm id
  have hsw_inv' : ∀ p ∈ streamWits,
      StreamStateInv prog.tags gEnv m' p.1 p.2.kind p.2 ∧ ¬ owned p.1 ∧
      (∀ ibw, p.2 = .inflateBack ibw → ¬ owned ibw.winBid) := by
    intro p hp
    obtain ⟨hp_inv, hp_not_own, hp_not_win⟩ := hst p hp
    by_cases hpsb : p.1 = sb
    · have hpeq := eq_of_nodup_map_fst_da hnd_sw_fst hp hsw0_mem hpsb
      subst hpeq
      refine ⟨⟨hdw', ?_, hslk hsw0_inv.2.2⟩, hp_not_own, fun _ h => by cases h⟩
      obtain ⟨dt, hdt⟩ := hsw0_inv.2.1
      have hsb_ne : sb ≠ dw.stBid := fun heq => hsb_not_own (heq ▸ hst_own)
      obtain ⟨sblk, hsblk⟩ : ∃ sblk, m.blocks sb = some sblk := by
        rcases hdw.1.2.2.1.symm ▸ (rfl : readField? prog.tags m (.ptr sb 0) "z_stream_s" "state" = _) with _
        exact strm_blk_some_of_state_field hInv.2.1 hdw.1.2.2.1
      exact ⟨dt, by rw [readIntField?_congr_block prog.tags
        (heff.2.2.1 sb (by simp [hsblk]) (touchesBlock_nil sb) hsb_ne id)]; exact hdt⟩
    · have hp_ne_err : p.1 ≠ os.errnoBlk := stream_ne_errno_da hInv hp_inv
      have hne_pq : p ≠ (sb, .deflate dw) := fun heq => hpsb (by rw [heq])
      have hdisj_p := flat_disj_da hnd_sflat hsw0_mem hp hne_pq
      refine ⟨LocalEffect_to_ZlibInv_untouched_stream (LocalEffect.to_osLocalEffect heff)
        hp_inv (fun hm => hp_not_own ((hown p.1).mpr (mem_allOwnedList_of_stream hp hm)))
        ⟨touchesBlock_nil _, fun heq => hp_not_own (heq ▸ hst_own), id, hp_ne_err, fun _ => rfl⟩
        (fun y hy => ⟨touchesBlock_nil _,
          fun heq => hdisj_p y hy (heq ▸ by simp [StreamWit.ownedList, DeflateWitness.ownedList]), id,
          fun heq => (hInv.owned_heap_not_m0 ((hown y).mpr (mem_allOwnedList_of_stream hp hy))).2.2
            (heq.trans hInv.toBaseInv.errnoBlkEq),
          fun _ => rfl⟩)
        hroG (fun _ _ => ⟨id, fun _ => rfl⟩), hp_not_own, hp_not_win⟩
  have hgz_inv' : ∀ gw ∈ gzWits, GzStateInv prog.tags gEnv m' gw := fun gw hgw =>
    LocalEffect_to_ZlibInv_untouched_gz (LocalEffect.to_osLocalEffect heff) (hgz gw hgw)
      (fun y hy => ⟨touchesBlock_nil _,
        fun heq => hdisj_sg dw.stBid
          (List.mem_flatMap.mpr ⟨(sb, .deflate dw), hsw0_mem, by simp [StreamWit.ownedList, DeflateWitness.ownedList]⟩)
          (List.mem_flatMap.mpr ⟨gw, hgw, heq ▸ hy⟩),
        id,
        fun heq => (hInv.owned_heap_not_m0 ((hown y).mpr (mem_allOwnedList_of_gz hgw hy))).2.2
          (heq.trans hInv.toBaseInv.errnoBlkEq),
        fun _ => rfl⟩) hroG
  exact LocalEffect_to_ZlibInv hInv heff hm0_ok streamWits gzWits hms hmg hnd_v hnd_all hown hsw_inv' hgz_inv'
    (fun gw hgw => hInv.gzSafe_of_blocks hmg hgw
      (heff.2.2.1 gw.gzBid
        (by obtain ⟨b, hb, _⟩ := (hgz gw hgw).owned_heap gw.gzBid (by simp [GzWitness.ownedList]); simp [hb])
        (touchesBlock_nil _)
        (fun heq => hdisj_sg dw.stBid
          (List.mem_flatMap.mpr ⟨(sb, .deflate dw), hsw0_mem, by simp [StreamWit.ownedList, DeflateWitness.ownedList]⟩)
          (List.mem_flatMap.mpr ⟨gw, hgw, heq ▸ by simp [GzWitness.ownedList]⟩)) id) rfl)
      (fun gw hgw => hInv.gzRest_of_blocks hmg hgw (heff.2.2.1 gw.gzBid
        (by obtain ⟨b, hb, _⟩ := (hgz gw hgw).owned_heap gw.gzBid (by simp [GzWitness.ownedList]); simp [hb])
        (touchesBlock_nil _)
        (fun heq => hdisj_sg dw.stBid
          (List.mem_flatMap.mpr ⟨(sb, .deflate dw), hsw0_mem, by simp [StreamWit.ownedList, DeflateWitness.ownedList]⟩)
          (List.mem_flatMap.mpr ⟨gw, hgw, heq ▸ by simp [GzWitness.ownedList]⟩)) id)) (noNewStreams (fun _ h => h))
      (Or.inl ⟨touchesBlock_nil _, fun h => hInv.owned_ne_errno hst_own h.symm⟩)

end Zlib.Proof.DeflateApi

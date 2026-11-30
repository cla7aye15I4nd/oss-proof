import Zlib.Proof.Deflate.Main.StatusInv

/-!
# `deflate()` — `DeflateStateInv` after a `status := k` / `wrap := w'` write (`Zlib.Proof.DeflateMainTrlInv`)

Copies of `dm_inv_setStatus` / `dm_inv_after_status` (`DeflateMainStatusInv`) for a general status value
(`dmg_inv_after_statusK`, with the two status-dependent rest clauses as premises) and for the `wrap` field
(`dmt_inv_after_wrap`).
-/

namespace Zlib.Proof.DeflateMainTrl

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate Zlib.Proof

theorem dmg_inv_setStatusK {tags : TypeEnv} {gEnv : Env} {m1 m2 : Mem} {sb : BlockId}
    {soff : Int64} {dw : DeflateWitness}
    (hinv : DeflateStateInv tags gEnv m1 (.ptr sb soff) dw)
    (hsb : m2.blocks sb = m1.blocks sb)
    (hwin : m2.blocks dw.winBid = m1.blocks dw.winBid)
    (hprv : m2.blocks dw.prevBid = m1.blocks dw.prevBid)
    (hhd : m2.blocks dw.headBid = m1.blocks dw.headBid)
    (hpbf : m2.blocks dw.pbufBid = m1.blocks dw.pbufBid)
    (hst2 : HeapRwBlock m2 dw.stBid 5968 8)
    (hrf : ∀ fld, fld ≠ "status" →
      readField? tags m2 (.ptr dw.stBid 0) "internal_state" fld =
        readField? tags m1 (.ptr dw.stBid 0) "internal_state" fld)
    (hrv : ∀ (off : Nat), 212 ≤ off → off < 5968 → ∀ (ty : CTy),
      Sem.readVal tags m2 dw.stBid (Int64.ofNat off) ty = Sem.readVal tags m1 dw.stBid (Int64.ofNat off) ty)
    {k : Int} (hstN : readIntField? tags m2 (.ptr dw.stBid 0) "internal_state" "status" = some k)
    (hk : k ∈ ([42, 57, 69, 73, 91, 103, 113, 666] : List Int))
    (hbiK : k < 113 → ∀ bv, readIntField? tags m2 (.ptr dw.stBid 0) "internal_state" "bi_valid" = some bv → bv < 8)
    (hgzK : readField? tags m2 (.ptr dw.stBid 0) "internal_state" "gzhead" = some .null →
      k ∉ ([69, 73, 91, 103] : List Int))
    (hold : k ≠ 666 → readIntField? tags m1 (.ptr dw.stBid 0) "internal_state" "status" ≠ some 666) :
    DeflateStateInv tags gEnv m2 (.ptr sb soff) dw := by
  have hn : ∀ fld, fld ≠ "status" →
      readNatField? tags m2 (.ptr dw.stBid 0) "internal_state" fld =
        readNatField? tags m1 (.ptr dw.stBid 0) "internal_state" fld :=
    fun fld hf => by unfold readNatField?; rw [hrf fld hf]
  have hi : ∀ fld, fld ≠ "status" →
      readIntField? tags m2 (.ptr dw.stBid 0) "internal_state" fld =
        readIntField? tags m1 (.ptr dw.stBid 0) "internal_state" fld :=
    fun fld hf => by unfold readIntField?; rw [hrf fld hf]
  have hzs : ∀ fld, readField? tags m2 (.ptr sb soff) "z_stream_s" fld =
      readField? tags m1 (.ptr sb soff) "z_stream_s" fld := fun _ => readField?_congr_block tags hsb
  rcases hinv with ⟨hcore, ⟨hbi, hgz, hmatch⟩, hstrict, hidle⟩
  rcases hcore with ⟨hnd, _hhst, hs1, hs2, hs3, hop, had, hstrm_f, hstat, hwrap, hgz0, hsc,
    hw, hpbuf, hdesc, htr, hlt, hdt, hblt, hblc, hdep, hchain, hsym⟩
  refine ⟨⟨hnd, hst2, (hzs _).trans hs1, (hzs _).trans hs2, (hzs _).trans hs3,
    by rw [hzs]; exact hop, by unfold readNatField? at had ⊢; rw [hzs]; exact had,
    (hrf "strm" (by decide)).trans hstrm_f,
    ⟨k, hstN, hk⟩,
    (let ⟨w, r, lo, hi', hn⟩ := hwrap; ⟨w, (hi "wrap" (by decide)).trans r, lo, hi', fun h => by
      by_cases hk6 : k = 666
      · rw [hstN, hk6]
      · exact absurd (hn h) (hold hk6)⟩),
    by rw [hrf "gzhead" (by decide)]; exact hgz0,
    ?_, ?_, ?_, ?_, ?_,
    fun i hi' => by rw [hrv _ (by omega) (by omega), hrv _ (by omega) (by omega)]; exact hlt i hi',
    fun i hi' => by rw [hrv _ (by omega) (by omega), hrv _ (by omega) (by omega)]; exact hdt i hi',
    fun i hi' => by rw [hrv _ (by omega) (by omega), hrv _ (by omega) (by omega)]; exact hblt i hi',
    fun i hi' => by rw [hrv _ (by omega) (by omega)]; exact hblc i hi',
    fun i hi' => by rw [hrv _ (by omega) (by omega)]; exact hdep i hi',
    ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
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
      (hrv 2904 (by omega) (by omega) _).trans d1, (hrv 2920 (by omega) (by omega) _).trans d2,
      (hrv 2928 (by omega) (by omega) _).trans d3, (hrv 2944 (by omega) (by omega) _).trans d4,
      (hrv 2952 (by omega) (by omega) _).trans d5, (hrv 2968 (by omega) (by omega) _).trans d6⟩
  · rcases htr with ⟨a1, a2, a3, a4, a5, v1, v2, v3, r1, r2, k1, k2, k3, k4⟩
    exact ⟨a1, a2, a3, a4, a5,
      (hrv 2912 (by omega) (by omega) _).trans v1, (hrv 2936 (by omega) (by omega) _).trans v2,
      (hrv 2960 (by omega) (by omega) _).trans v3,
      (hi "heap_len" (by decide)).trans r1, (hi "heap_max" (by decide)).trans r2, k1, k2, k3, k4⟩
  · intro lv mt ws hs ss' ins f1 f2 f4 f5 f6 f7
    rw [hi "level" (by decide)] at f1; rw [hn "matches" (by decide)] at f2
    rw [hn "w_size" (by decide)] at f4; rw [hn "hash_size" (by decide)] at f5
    rw [hn "strstart" (by decide)] at f6; rw [hn "insert" (by decide)] at f7
    obtain ⟨c2, c3⟩ := hchain lv mt ws hs ss' ins f1 f2 f4 f5 f6 f7
    exact ⟨fun ho => (c2 ho).congr_blocks hhd hprv, fun ha => (c3 ha).congr_blocks hhd hprv⟩
  · rcases hsym with ⟨litBuf, symNext, optLen, staticLen, pblk, h1, h2, h3, h4, hp, ho, hs, hm, hd, hlt', hdt', hblt'⟩
    exact ⟨litBuf, symNext, optLen, staticLen, pblk,
      (hn "lit_bufsize" (by decide)).trans h1, (hn "sym_next" (by decide)).trans h2,
      (hn "opt_len" (by decide)).trans h3, (hn "static_len" (by decide)).trans h4,
      hpbf ▸ hp, ho, hs, hm, hd,
      fun i hi' => by rw [hrv _ (by omega) (by omega)] <;> first | exact hlt' i hi' | (first | rfl | (rw [sizeofTy_int]; decide) | decide | simp [sizeofTy, sizeofTy_int, IntKind.bytes]),
      fun i hi' => by rw [hrv _ (by omega) (by omega)] <;> first | exact hdt' i hi' | (first | rfl | (rw [sizeofTy_int]; decide) | decide | simp [sizeofTy, sizeofTy_int, IntKind.bytes]),
      fun i hi' => by rw [hrv _ (by omega) (by omega)] <;> first | exact hblt' i hi' | (first | rfl | (rw [sizeofTy_int]; decide) | decide | simp [sizeofTy, sizeofTy_int, IntKind.bytes])⟩
  · intro st bv h1 h2 h3
    rw [hstN] at h1; injection h1 with e; subst e; exact hbiK h3 bv h2
  · intro hg st h1
    rw [hstN] at h1; injection h1 with e; subst e; exact hgzK hg
  · intro ml ma lk lv sg lf bs ss' ins f1 f2 f3 f4 f5 f6 f7 f8 f9
    rw [hn "match_length" (by decide)] at f1; rw [hi "match_available" (by decide)] at f2
    rw [hn "lookahead" (by decide)] at f3; rw [hi "level" (by decide)] at f4
    rw [hi "strategy" (by decide)] at f5; rw [hi "block_start" (by decide)] at f7
    rw [hn "strstart" (by decide)] at f8; rw [hn "insert" (by decide)] at f9
    rw [hi "last_flush" (by decide)] at f6
    exact hmatch ml ma lk lv sg lf bs ss' ins f1 f2 f3 f4 f5 f6 f7 f8 f9
  · refine ⟨?_, DeflateHeadHorizon.of_reads (hi "level" (by decide)) (hn "matches" (by decide))
      (hn "hash_size" (by decide)) (hn "w_size" (by decide)) (hn "strstart" (by decide)) (hn "lookahead" (by decide))
      hhd hstrict.2⟩
    intro lv mt hs ws ss' ins f1 f2 f3 f4 f5 f6
    rw [hi "level" (by decide)] at f1; rw [hn "matches" (by decide)] at f2
    rw [hn "hash_size" (by decide)] at f3; rw [hn "w_size" (by decide)] at f4
    rw [hn "strstart" (by decide)] at f5; rw [hn "insert" (by decide)] at f6
    obtain ⟨hh1, hh2⟩ := hstrict.1 lv mt hs ws ss' ins f1 f2 f3 f4 f5 f6
    refine ⟨fun ho i hi' => ?_, fun ha => (hh2 ha).congr_blocks hhd hprv⟩
    obtain ⟨hv, hrv', hlt2⟩ := hh1 ho i hi'
    exact ⟨hv, by rw [readVal_eq_of_blocks_eq tags hhd]; exact hrv', hlt2⟩
  · intro lk lv lf bs ss' f1 f2 f3 f4 f5
    rw [hn "lookahead" (by decide)] at f1; rw [hi "level" (by decide)] at f2
    rw [hi "last_flush" (by decide)] at f3
    rw [hi "block_start" (by decide)] at f4; rw [hn "strstart" (by decide)] at f5
    exact hidle lk lv lf bs ss' f1 f2 f3 f4 f5


/-- `DeflateStateInv` after the `last_flush` write of `deflate()` (`MemMutRange` on bytes 76..80). -/
theorem dmg_inv_after_statusK {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0)
    {mc m3 : Mem} {os : OSState} {sb : BlockId} {soff : Int64} {dw : DeflateWitness}
    (hinv : DeflateStateInv prog.tags gEnv mc (.ptr sb soff) dw) (hsbo : sb ∉ dw.ownedList)
    (hne : dw.stBid ≠ os.errnoBlk)
    (hmut : MemMutRange mc m3 dw.stBid 8 12)
    {k : Int} (hrd : readIntField? prog.tags m3 (.ptr dw.stBid 0) "internal_state" "status" = some k)
    (hk : k ∈ ([42, 57, 69, 73, 91, 103, 113, 666] : List Int))
    (hbiK : k < 113 → ∀ bv, readIntField? prog.tags m3 (.ptr dw.stBid 0) "internal_state" "bi_valid" = some bv → bv < 8)
    (hgzK : readField? prog.tags m3 (.ptr dw.stBid 0) "internal_state" "gzhead" = some .null →
      k ∉ ([69, 73, 91, 103] : List Int))
    (hold : k ≠ 666 → readIntField? prog.tags mc (.ptr dw.stBid 0) "internal_state" "status" ≠ some 666) :
    DeflateStateInv prog.tags gEnv m3 (.ptr sb soff) dw := by
  have hok := internalStateLayoutOK_of_init h
  have hcomp := internalStateSchemaComplete_of_init h
  obtain ⟨hnd, ⟨sblk, hsb, hsk, hsp, hssz, hsal⟩, _⟩ := hinv.1
  have hother : ∀ x, x ≠ dw.stBid → m3.blocks x = mc.blocks x := hmut.2.1
  have hnd' := hnd
  simp only [DeflateWitness.ownedList, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
    not_or] at hnd'
  obtain ⟨⟨n1, n2, n3, n4⟩, _⟩ := hnd'
  have hsbne : sb ≠ dw.stBid := fun e => hsbo (by rw [e]; simp [DeflateWitness.ownedList])
  obtain ⟨sblk', hsb', hmeta, _⟩ := hmut.2.2 sblk hsb
  refine dmg_inv_setStatusK hinv (hother sb hsbne) (hother _ (Ne.symm n1)) (hother _ (Ne.symm n2))
    (hother _ (Ne.symm n3)) (hother _ (Ne.symm n4))
    ⟨sblk', hsb', hmeta.2.2.2.1.trans hsk, hmeta.2.2.1.trans hsp, by rw [hmeta.1]; exact hssz,
      by rw [hmeta.2.1]; exact hsal⟩ ?_ ?_ hrd hk hbiK hgzK hold
  · intro fld hfld
    unfold readField?
    cases hfl : fieldLayout? prog.tags (.structTy "internal_state") fld with
    | none => rfl
    | some p =>
      obtain ⟨foff, fty⟩ := p
      simp only [bind, Option.bind]
      obtain ⟨fd, hmem, hname, hoff, hty⟩ := hcomp fld foff fty hfl
      have hlf_mem := (StructSchema.field?_mem (fld := "status") (s := internalStateSchema)
        (fd := ⟨"status", 8, .int .i32, 4, 4⟩) (by deflate_schema_field_tac)).1
      have hdisj := hok.pairwise_disjoint hmem hlf_mem (by rw [hname]; exact hfld)
      have hsz := (hok.fieldSizesAligns fd hmem).1
      have hlt := (hok.fieldMeta hmem).2.1
      have hsize : internalStateSchema.size = 5968 := rfl
      subst hoff hty
      refine GzlibCore.readVal_eq_of_memMutRange hmut hsb hne (d7_off_nonneg _ (by omega)) ?_
      rw [d7_off _ (by omega), hsz]
      dsimp only at hdisj
      omega
  · intro off h1 h2 ty
    by_cases hz : sizeofTy prog.tags ty = 0
    · exact GzlibCore.readVal_eq_of_memMutRange hmut hsb hne (by
        rw [int64_ofNat_toInt_dw (by omega)]; omega) (Or.inl (by rw [int64_ofNat_toInt_dw (by omega)]; simp; omega))
    · exact GzlibCore.readVal_eq_of_memMutRange hmut hsb hne (by
        rw [int64_ofNat_toInt_dw (by omega)]; omega) (Or.inl (by rw [int64_ofNat_toInt_dw (by omega)]; simp; omega))


theorem dmt_inv_setWrap {tags : TypeEnv} {gEnv : Env} {m1 m2 : Mem} {sb : BlockId}
    {soff : Int64} {dw : DeflateWitness}
    (hinv : DeflateStateInv tags gEnv m1 (.ptr sb soff) dw)
    (hsb : m2.blocks sb = m1.blocks sb)
    (hwin : m2.blocks dw.winBid = m1.blocks dw.winBid)
    (hprv : m2.blocks dw.prevBid = m1.blocks dw.prevBid)
    (hhd : m2.blocks dw.headBid = m1.blocks dw.headBid)
    (hpbf : m2.blocks dw.pbufBid = m1.blocks dw.pbufBid)
    (hst2 : HeapRwBlock m2 dw.stBid 5968 8)
    (hrf : ∀ fld, fld ≠ "wrap" →
      readField? tags m2 (.ptr dw.stBid 0) "internal_state" fld =
        readField? tags m1 (.ptr dw.stBid 0) "internal_state" fld)
    (hrv : ∀ (off : Nat), 212 ≤ off → off < 5968 → ∀ (ty : CTy),
      Sem.readVal tags m2 dw.stBid (Int64.ofNat off) ty = Sem.readVal tags m1 dw.stBid (Int64.ofNat off) ty)
    {w' : Int} (hwN : readIntField? tags m2 (.ptr dw.stBid 0) "internal_state" "wrap" = some w')
    (hw' : -2 ≤ w' ∧ w' ≤ 2)
    (hwS : w' < 0 → readIntField? tags m1 (.ptr dw.stBid 0) "internal_state" "status" = some 666) :
    DeflateStateInv tags gEnv m2 (.ptr sb soff) dw := by
  have hn : ∀ fld, fld ≠ "wrap" →
      readNatField? tags m2 (.ptr dw.stBid 0) "internal_state" fld =
        readNatField? tags m1 (.ptr dw.stBid 0) "internal_state" fld :=
    fun fld hf => by unfold readNatField?; rw [hrf fld hf]
  have hi : ∀ fld, fld ≠ "wrap" →
      readIntField? tags m2 (.ptr dw.stBid 0) "internal_state" fld =
        readIntField? tags m1 (.ptr dw.stBid 0) "internal_state" fld :=
    fun fld hf => by unfold readIntField?; rw [hrf fld hf]
  have hzs : ∀ fld, readField? tags m2 (.ptr sb soff) "z_stream_s" fld =
      readField? tags m1 (.ptr sb soff) "z_stream_s" fld := fun _ => readField?_congr_block tags hsb
  rcases hinv with ⟨hcore, ⟨hbi, hgz, hmatch⟩, hstrict, hidle⟩
  rcases hcore with ⟨hnd, _hhst, hs1, hs2, hs3, hop, had, hstrm_f, hstat, hwrap, hgz0, hsc,
    hw, hpbuf, hdesc, htr, hlt, hdt, hblt, hblc, hdep, hchain, hsym⟩
  refine ⟨⟨hnd, hst2, (hzs _).trans hs1, (hzs _).trans hs2, (hzs _).trans hs3,
    by rw [hzs]; exact hop, by unfold readNatField? at had ⊢; rw [hzs]; exact had,
    (hrf "strm" (by decide)).trans hstrm_f,
    by rw [hi "status" (by decide)]; exact hstat,
    ⟨w', hwN, hw'.1, hw'.2, fun h => by rw [hi "status" (by decide)]; exact hwS h⟩,
    by rw [hrf "gzhead" (by decide)]; exact hgz0,
    ?_, ?_, ?_, ?_, ?_,
    fun i hi' => by rw [hrv _ (by omega) (by omega), hrv _ (by omega) (by omega)]; exact hlt i hi',
    fun i hi' => by rw [hrv _ (by omega) (by omega), hrv _ (by omega) (by omega)]; exact hdt i hi',
    fun i hi' => by rw [hrv _ (by omega) (by omega), hrv _ (by omega) (by omega)]; exact hblt i hi',
    fun i hi' => by rw [hrv _ (by omega) (by omega)]; exact hblc i hi',
    fun i hi' => by rw [hrv _ (by omega) (by omega)]; exact hdep i hi',
    ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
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
      (hrv 2904 (by omega) (by omega) _).trans d1, (hrv 2920 (by omega) (by omega) _).trans d2,
      (hrv 2928 (by omega) (by omega) _).trans d3, (hrv 2944 (by omega) (by omega) _).trans d4,
      (hrv 2952 (by omega) (by omega) _).trans d5, (hrv 2968 (by omega) (by omega) _).trans d6⟩
  · rcases htr with ⟨a1, a2, a3, a4, a5, v1, v2, v3, r1, r2, k1, k2, k3, k4⟩
    exact ⟨a1, a2, a3, a4, a5,
      (hrv 2912 (by omega) (by omega) _).trans v1, (hrv 2936 (by omega) (by omega) _).trans v2,
      (hrv 2960 (by omega) (by omega) _).trans v3,
      (hi "heap_len" (by decide)).trans r1, (hi "heap_max" (by decide)).trans r2, k1, k2, k3, k4⟩
  · intro lv mt ws hs ss' ins f1 f2 f4 f5 f6 f7
    rw [hi "level" (by decide)] at f1; rw [hn "matches" (by decide)] at f2
    rw [hn "w_size" (by decide)] at f4; rw [hn "hash_size" (by decide)] at f5
    rw [hn "strstart" (by decide)] at f6; rw [hn "insert" (by decide)] at f7
    obtain ⟨c2, c3⟩ := hchain lv mt ws hs ss' ins f1 f2 f4 f5 f6 f7
    exact ⟨fun ho => (c2 ho).congr_blocks hhd hprv, fun ha => (c3 ha).congr_blocks hhd hprv⟩
  · rcases hsym with ⟨litBuf, symNext, optLen, staticLen, pblk, h1, h2, h3, h4, hp, ho, hs, hm, hd, hlt', hdt', hblt'⟩
    exact ⟨litBuf, symNext, optLen, staticLen, pblk,
      (hn "lit_bufsize" (by decide)).trans h1, (hn "sym_next" (by decide)).trans h2,
      (hn "opt_len" (by decide)).trans h3, (hn "static_len" (by decide)).trans h4,
      hpbf ▸ hp, ho, hs, hm, hd,
      fun i hi' => by rw [hrv _ (by omega) (by omega)] <;> first | exact hlt' i hi' | (first | rfl | (rw [sizeofTy_int]; decide) | decide | simp [sizeofTy, sizeofTy_int, IntKind.bytes]),
      fun i hi' => by rw [hrv _ (by omega) (by omega)] <;> first | exact hdt' i hi' | (first | rfl | (rw [sizeofTy_int]; decide) | decide | simp [sizeofTy, sizeofTy_int, IntKind.bytes]),
      fun i hi' => by rw [hrv _ (by omega) (by omega)] <;> first | exact hblt' i hi' | (first | rfl | (rw [sizeofTy_int]; decide) | decide | simp [sizeofTy, sizeofTy_int, IntKind.bytes])⟩
  · intro st bv h1 h2 h3
    rw [hi "status" (by decide)] at h1; rw [hi "bi_valid" (by decide)] at h2; exact hbi st bv h1 h2 h3
  · intro hg st h1
    rw [hrf "gzhead" (by decide)] at hg; rw [hi "status" (by decide)] at h1; exact hgz hg st h1
  · intro ml ma lk lv sg lf bs ss' ins f1 f2 f3 f4 f5 f6 f7 f8 f9
    rw [hn "match_length" (by decide)] at f1; rw [hi "match_available" (by decide)] at f2
    rw [hn "lookahead" (by decide)] at f3; rw [hi "level" (by decide)] at f4
    rw [hi "strategy" (by decide)] at f5; rw [hi "block_start" (by decide)] at f7
    rw [hn "strstart" (by decide)] at f8; rw [hn "insert" (by decide)] at f9
    rw [hi "last_flush" (by decide)] at f6
    exact hmatch ml ma lk lv sg lf bs ss' ins f1 f2 f3 f4 f5 f6 f7 f8 f9
  · refine ⟨?_, DeflateHeadHorizon.of_reads (hi "level" (by decide)) (hn "matches" (by decide))
      (hn "hash_size" (by decide)) (hn "w_size" (by decide)) (hn "strstart" (by decide)) (hn "lookahead" (by decide))
      hhd hstrict.2⟩
    intro lv mt hs ws ss' ins f1 f2 f3 f4 f5 f6
    rw [hi "level" (by decide)] at f1; rw [hn "matches" (by decide)] at f2
    rw [hn "hash_size" (by decide)] at f3; rw [hn "w_size" (by decide)] at f4
    rw [hn "strstart" (by decide)] at f5; rw [hn "insert" (by decide)] at f6
    obtain ⟨hh1, hh2⟩ := hstrict.1 lv mt hs ws ss' ins f1 f2 f3 f4 f5 f6
    refine ⟨fun ho i hi' => ?_, fun ha => (hh2 ha).congr_blocks hhd hprv⟩
    obtain ⟨hv, hrv', hlt2⟩ := hh1 ho i hi'
    exact ⟨hv, by rw [readVal_eq_of_blocks_eq tags hhd]; exact hrv', hlt2⟩
  · intro lk lv lf bs ss' f1 f2 f3 f4 f5
    rw [hn "lookahead" (by decide)] at f1; rw [hi "level" (by decide)] at f2
    rw [hi "last_flush" (by decide)] at f3
    rw [hi "block_start" (by decide)] at f4; rw [hn "strstart" (by decide)] at f5
    exact hidle lk lv lf bs ss' f1 f2 f3 f4 f5


/-- `DeflateStateInv` after the `last_flush` write of `deflate()` (`MemMutRange` on bytes 76..80). -/
theorem dmt_inv_after_wrap {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0)
    {mc m3 : Mem} {os : OSState} {sb : BlockId} {soff : Int64} {dw : DeflateWitness}
    (hinv : DeflateStateInv prog.tags gEnv mc (.ptr sb soff) dw) (hsbo : sb ∉ dw.ownedList)
    (hne : dw.stBid ≠ os.errnoBlk)
    (hmut : MemMutRange mc m3 dw.stBid 48 52)
    {w' : Int} (hrd : readIntField? prog.tags m3 (.ptr dw.stBid 0) "internal_state" "wrap" = some w')
    (hw' : -2 ≤ w' ∧ w' ≤ 2)
    (hwS : w' < 0 → readIntField? prog.tags mc (.ptr dw.stBid 0) "internal_state" "status" = some 666) :
    DeflateStateInv prog.tags gEnv m3 (.ptr sb soff) dw := by
  have hok := internalStateLayoutOK_of_init h
  have hcomp := internalStateSchemaComplete_of_init h
  obtain ⟨hnd, ⟨sblk, hsb, hsk, hsp, hssz, hsal⟩, _⟩ := hinv.1
  have hother : ∀ x, x ≠ dw.stBid → m3.blocks x = mc.blocks x := hmut.2.1
  have hnd' := hnd
  simp only [DeflateWitness.ownedList, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
    not_or] at hnd'
  obtain ⟨⟨n1, n2, n3, n4⟩, _⟩ := hnd'
  have hsbne : sb ≠ dw.stBid := fun e => hsbo (by rw [e]; simp [DeflateWitness.ownedList])
  obtain ⟨sblk', hsb', hmeta, _⟩ := hmut.2.2 sblk hsb
  refine dmt_inv_setWrap hinv (hother sb hsbne) (hother _ (Ne.symm n1)) (hother _ (Ne.symm n2))
    (hother _ (Ne.symm n3)) (hother _ (Ne.symm n4))
    ⟨sblk', hsb', hmeta.2.2.2.1.trans hsk, hmeta.2.2.1.trans hsp, by rw [hmeta.1]; exact hssz,
      by rw [hmeta.2.1]; exact hsal⟩ ?_ ?_ hrd hw' hwS
  · intro fld hfld
    unfold readField?
    cases hfl : fieldLayout? prog.tags (.structTy "internal_state") fld with
    | none => rfl
    | some p =>
      obtain ⟨foff, fty⟩ := p
      simp only [bind, Option.bind]
      obtain ⟨fd, hmem, hname, hoff, hty⟩ := hcomp fld foff fty hfl
      have hlf_mem := (StructSchema.field?_mem (fld := "wrap") (s := internalStateSchema)
        (fd := ⟨"wrap", 48, .int .i32, 4, 4⟩) (by deflate_schema_field_tac)).1
      have hdisj := hok.pairwise_disjoint hmem hlf_mem (by rw [hname]; exact hfld)
      have hsz := (hok.fieldSizesAligns fd hmem).1
      have hlt := (hok.fieldMeta hmem).2.1
      have hsize : internalStateSchema.size = 5968 := rfl
      subst hoff hty
      refine GzlibCore.readVal_eq_of_memMutRange hmut hsb hne (d7_off_nonneg _ (by omega)) ?_
      rw [d7_off _ (by omega), hsz]
      dsimp only at hdisj
      omega
  · intro off h1 h2 ty
    by_cases hz : sizeofTy prog.tags ty = 0
    · exact GzlibCore.readVal_eq_of_memMutRange hmut hsb hne (by
        rw [int64_ofNat_toInt_dw (by omega)]; omega) (Or.inl (by rw [int64_ofNat_toInt_dw (by omega)]; simp; omega))
    · exact GzlibCore.readVal_eq_of_memMutRange hmut hsb hne (by
        rw [int64_ofNat_toInt_dw (by omega)]; omega) (Or.inl (by rw [int64_ofNat_toInt_dw (by omega)]; simp; omega))

end Zlib.Proof.DeflateMainTrl

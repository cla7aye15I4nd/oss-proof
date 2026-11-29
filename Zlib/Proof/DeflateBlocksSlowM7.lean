import Zlib.Proof.DeflateBlocksBlockStart

/-!
# M7: `deflate_slow`'s lazy-literal `FLUSH_BLOCK_ONLY` (`Zlib.Proof.DeflateBlocksSlowM7`)

The `match_available` arm of `deflate_slow` runs
`_tr_tally_lit(s, s->window[s->strstart-1], bflush); if (bflush) FLUSH_BLOCK_ONLY(s, 0);
 s->strstart++; s->lookahead--; if (s->strm->avail_out == 0) return need_more;`.

**Finding (M7, confirmed).** Inside `FLUSH_BLOCK_ONLY`, `_tr_flush_block` is called while the full
`DeflateStateInv` still holds (`match_available = 1`, `block_start < strstart`). Then
`s->block_start = s->strstart` runs with `match_available = 1`, and `flush_pending(s->strm)` is
called. At that call `DeflateStateInv` is *false*: `DeflateBaseRestExtra` demands
`match_available = 1 → block_start < strstart` (`not_deflateStateInv_M7`). Hence
`FlushPendingPre2` (and the frozen `FlushPendingPre`) can **not** be met there
(`not_flushPendingPre2_M7`). The only violated clause is that one; everything else holds
(`deflateStateInvM7_setBlockStart`).

The weakest precondition that suffices is `FlushPendingPreM7`: `FlushPendingPre2` with
`DeflateStateInv` replaced by `DeflateStateInvM7`, i.e. the same invariant with the lazy clause
relaxed to `match_available = 1 → block_start ≤ strstart`. `flush_pending` reads and writes only
`pending`, `pending_out`, `bi_buf`/`bi_valid` (via `_tr_flush_bits`) and the `z_stream` output fields,
never `match_available` / `block_start` / `strstart`.

After the following `s->strstart++` the strict clause is back (`block_start = old strstart <
old strstart + 1`), and `deflateStateInv_of_M7` turns `DeflateStateInvM7` plus that strict clause into the
full `DeflateStateInv`. The `avail_out == 0` `need_more` return with `match_available = 1` is
compatible with `FrozenDeflateBlockPost`: `DeflateBlockPost` asks for `match_available = 0` only for
`block_done` / `finish_done` (`r ∈ {1, 3}`), not for `need_more` (`r = 0`).

**M12 (callee interface).** `FrozenFlushPendingPost` (like `FlushPendingPost`) is stated with
`DeflateStateInv` at both the entry and the exit memory, so weakening only the precondition is not enough.
The `flush_pending` spec must be parametric in the rest-invariant (`FlushPendingSpecM7`: pre
`FlushPendingPreM7`, post giving `DeflateStateInvM7` at exit), or expose a frame post (only
`pending`, `pending_out`, `bi_buf`, `bi_valid` and the output-side `z_stream` fields change), from which the
caller re-derives `DeflateStateInvM7`. The consolidated `FlushPendingPre` pass should account for this
call site.
-/

namespace Zlib.Proof

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate

/-- `DeflateBaseRestExtra` with the lazy clause relaxed to `block_start ≤ strstart`. -/
def DeflateBaseRestExtraM7 (tags : TypeEnv) (m : Mem) (dw : DeflateWitness) : Prop :=
  let s : Val := .ptr dw.stBid 0
  (∀ status biValid,
    readIntField? tags m s "internal_state" "status" = some status →
    readIntField? tags m s "internal_state" "bi_valid" = some biValid →
    status < 113 → biValid < 8) ∧
  (readField? tags m s "internal_state" "gzhead" = some .null →
    ∀ status, readIntField? tags m s "internal_state" "status" = some status →
      status ∉ ([69, 73, 91, 103] : List Int)) ∧
  (∀ matchLen matchAvail lookahead level strategy lastFlush blockStart strstart insert,
    readNatField? tags m s "internal_state" "match_length" = some matchLen →
    readIntField? tags m s "internal_state" "match_available" = some matchAvail →
    readNatField? tags m s "internal_state" "lookahead" = some lookahead →
    readIntField? tags m s "internal_state" "level" = some level →
    readIntField? tags m s "internal_state" "strategy" = some strategy →
    readIntField? tags m s "internal_state" "last_flush" = some lastFlush →
    readIntField? tags m s "internal_state" "block_start" = some blockStart →
    readNatField? tags m s "internal_state" "strstart" = some strstart →
    readNatField? tags m s "internal_state" "insert" = some insert →
    (3 ≤ matchLen → matchAvail = 1 ∧ matchLen ≤ lookahead + 1) ∧
    (matchAvail = 1 →
      4 ≤ level ∧ strategy ≠ 2 ∧ strategy ≠ 3 ∧ lastFlush ≠ -2 ∧ blockStart ≤ (strstart : Int)) ∧
    (3 ≤ lookahead → insert = 0))

/-- The invariant at the M7 call site. -/
def DeflateStateInvM7 (tags : TypeEnv) (gEnv : Env) (m : Mem) (strmPtr : Val) (dw : DeflateWitness) : Prop :=
  DeflateStateInvCore tags gEnv m strmPtr dw ∧
  (DeflateBaseRestExtraM7 tags m dw ∧ DeflateStrictHeadExtra tags m dw ∧ DeflateIdleLookExtra tags m dw)

/-- Weakest `flush_pending` precondition usable at the M7 call site. -/
def FlushPendingPreM7 (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (m : Mem) (os : OSState) (args : List Val) : Prop :=
  LibGlobalsOk prog gEnv m0 os0 m os ∧
  ∃ strmPtr sb soff dw nextOut availOut,
    args = [strmPtr] ∧ strmPtr = .ptr sb soff ∧
    TypedCell prog.tags m strmPtr (.structTy "z_stream_s") ∧
    DeflateStateInvM7 prog.tags gEnv m strmPtr dw ∧
    (∃ to_, readNatField? prog.tags m strmPtr "z_stream_s" "total_out" = some to_) ∧
    sb ∉ dw.ownedList ∧
    readField? prog.tags m strmPtr "z_stream_s" "next_out" = some nextOut ∧
    readNatField? prog.tags m strmPtr "z_stream_s" "avail_out" = some availOut ∧
    (availOut = 0 ∨ (Writable m nextOut availOut ∧
      DisjointFrom nextOut (fun b => b ∈ dw.ownedList ∨ b = sb))) ∧
    (∀ bv, readNatField? prog.tags m (.ptr dw.stBid 0) "internal_state" "bi_valid" = some bv →
      8 ≤ bv → readNatField? prog.tags m (.ptr dw.stBid 0) "internal_state" "sym_next" = some 0)

theorem deflateStateInvM7_of_inv {tags : TypeEnv} {gEnv : Env} {m : Mem} {p : Val} {dw : DeflateWitness}
    (h : DeflateStateInv tags gEnv m p dw) : DeflateStateInvM7 tags gEnv m p dw := by
  rcases h with ⟨hc, ⟨a, b, c⟩, hs, hi⟩
  refine ⟨hc, ⟨a, b, fun ml ma lk lv sg lf bs ss ins f1 f2 f3 f4 f5 f6 f7 f8 f9 => ?_⟩, hs, hi⟩
  obtain ⟨x, y, z⟩ := c ml ma lk lv sg lf bs ss ins f1 f2 f3 f4 f5 f6 f7 f8 f9
  exact ⟨x, fun hm => by obtain ⟨a1, a2, a3, a4, a5⟩ := y hm; exact ⟨a1, a2, a3, a4, by omega⟩, z⟩

/-- `DeflateStateInvM7` plus the strict lazy clause is the full invariant (restored by `strstart++`). -/
theorem deflateStateInv_of_M7 {tags : TypeEnv} {gEnv : Env} {m : Mem} {p : Val} {dw : DeflateWitness}
    (h : DeflateStateInvM7 tags gEnv m p dw)
    (hstrict : ∀ bs ss,
      readIntField? tags m (.ptr dw.stBid 0) "internal_state" "match_available" = some 1 →
      readIntField? tags m (.ptr dw.stBid 0) "internal_state" "block_start" = some bs →
      readNatField? tags m (.ptr dw.stBid 0) "internal_state" "strstart" = some ss → bs < (ss : Int)) :
    DeflateStateInv tags gEnv m p dw := by
  rcases h with ⟨hc, ⟨a, b, c⟩, hs, hi⟩
  refine ⟨hc, ⟨a, b, fun ml ma lk lv sg lf bs ss ins f1 f2 f3 f4 f5 f6 f7 f8 f9 => ?_⟩, hs, hi⟩
  obtain ⟨x, y, z⟩ := c ml ma lk lv sg lf bs ss ins f1 f2 f3 f4 f5 f6 f7 f8 f9
  refine ⟨x, fun hm => ?_, z⟩
  obtain ⟨a1, a2, a3, a4, _⟩ := y hm
  subst hm
  exact ⟨a1, a2, a3, a4, hstrict bs ss f2 f7 f8⟩

/-- At the M7 call site (`match_available = 1`, `block_start = strstart`) the full invariant is false. -/
theorem not_deflateStateInv_M7 {tags : TypeEnv} {gEnv : Env} {m : Mem} {p : Val} {dw : DeflateWitness}
    {ss : Nat}
    (hma : readIntField? tags m (.ptr dw.stBid 0) "internal_state" "match_available" = some 1)
    (hbs : readIntField? tags m (.ptr dw.stBid 0) "internal_state" "block_start" = some (ss : Int))
    (hss : readNatField? tags m (.ptr dw.stBid 0) "internal_state" "strstart" = some ss) :
    ¬ DeflateStateInv tags gEnv m p dw := by
  intro hinv
  rcases hinv with ⟨hcore, ⟨_, _, hmatch⟩, _, _⟩
  rcases hcore.2.2.2.2.2.2.2.2.2.2.2.2.1 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    bsS, mlS, _, maS, ssS, _, lkS, _, _, _, _, _, insS, _, _, _,
    q1, q2, _, q4, q5, _, q7, _, _, _, _, _, q13, _⟩
  rcases hcore.2.2.2.2.2.2.2.2.2.2.2.1 with ⟨_, _, lastFlush, level, strategy, _, _, _, r3, r5, _, _, r6, _, _⟩
  have e1 : maS = 1 := Option.some.inj (q4.symm.trans hma)
  have e2 : bsS = (ss : Int) := Option.some.inj (q1.symm.trans hbs)
  have e3 : ssS = ss := Option.some.inj (q5.symm.trans hss)
  have hm := (hmatch mlS maS lkS level strategy lastFlush bsS ssS insS q2 q4 q7 r5 r6 r3 q1 q5 q13).2.1 e1
  omega

/-- Hence `FlushPendingPre2` cannot be met at the M7 call site. -/
theorem not_flushPendingPre2_M7 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {m : Mem} {os : OSState}
    {args : List Val} {stBid : BlockId} {ss : Nat}
    (hst : ∀ p dw, DeflateStateInv prog.tags gEnv m p dw → dw.stBid = stBid)
    (hma : readIntField? prog.tags m (.ptr stBid 0) "internal_state" "match_available" = some 1)
    (hbs : readIntField? prog.tags m (.ptr stBid 0) "internal_state" "block_start" = some (ss : Int))
    (hss : readNatField? prog.tags m (.ptr stBid 0) "internal_state" "strstart" = some ss) :
    ¬ FlushPendingPre2 prog gEnv m0 os0 m os args := by
  rintro ⟨_, strmPtr, sb, soff, dw, _, _, _, _, _, hinv, _⟩
  have e := hst _ _ hinv
  subst e
  exact not_deflateStateInv_M7 hma hbs hss hinv

/-- The pre-`flush_pending` state of the M7 site satisfies `FlushPendingPreM7`, given the other
(non-invariant) clauses of `FlushPendingPre2`. -/
theorem flushPendingPreM7_of {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {m : Mem} {os : OSState}
    {sb : BlockId} {soff : Int64} {dw : DeflateWitness} {nextOut : Val} {availOut : Nat}
    (hlib : LibGlobalsOk prog gEnv m0 os0 m os)
    (htc : TypedCell prog.tags m (.ptr sb soff) (.structTy "z_stream_s"))
    (hinv : DeflateStateInvM7 prog.tags gEnv m (.ptr sb soff) dw)
    (hto : ∃ to_, readNatField? prog.tags m (.ptr sb soff) "z_stream_s" "total_out" = some to_)
    (hsb : sb ∉ dw.ownedList)
    (hno : readField? prog.tags m (.ptr sb soff) "z_stream_s" "next_out" = some nextOut)
    (hao : readNatField? prog.tags m (.ptr sb soff) "z_stream_s" "avail_out" = some availOut)
    (hwr : availOut = 0 ∨ (Writable m nextOut availOut ∧
      DisjointFrom nextOut (fun b => b ∈ dw.ownedList ∨ b = sb)))
    (hbv : ∀ bv, readNatField? prog.tags m (.ptr dw.stBid 0) "internal_state" "bi_valid" = some bv →
      8 ≤ bv → readNatField? prog.tags m (.ptr dw.stBid 0) "internal_state" "sym_next" = some 0) :
    FlushPendingPreM7 prog gEnv m0 os0 m os [.ptr sb soff] :=
  ⟨hlib, _, sb, soff, dw, nextOut, availOut, rfl, rfl, htc, hinv, hto, hsb, hno, hao, hwr, hbv⟩

theorem deflateStateInvM7_setBlockStart {tags : TypeEnv} {gEnv : Env} {m1 m2 : Mem} {sb : BlockId}
    {soff : Int64} {dw : DeflateWitness} {ss : Nat} {lvl : Int}
    (hinv : DeflateStateInv tags gEnv m1 (.ptr sb soff) dw)
    (hsb : m2.blocks sb = m1.blocks sb)
    (hwin : m2.blocks dw.winBid = m1.blocks dw.winBid)
    (hprv : m2.blocks dw.prevBid = m1.blocks dw.prevBid)
    (hhd : m2.blocks dw.headBid = m1.blocks dw.headBid)
    (hpbf : m2.blocks dw.pbufBid = m1.blocks dw.pbufBid)
    (hst2 : HeapRwBlock m2 dw.stBid 5968 8)
    (hrf : ∀ fld, fld ≠ "block_start" →
      readField? tags m2 (.ptr dw.stBid 0) "internal_state" fld =
        readField? tags m1 (.ptr dw.stBid 0) "internal_state" fld)
    (hrv : ∀ (off : Nat), 212 ≤ off → off < 5968 → ∀ (ty : CTy),
      Sem.readVal tags m2 dw.stBid (Int64.ofNat off) ty = Sem.readVal tags m1 dw.stBid (Int64.ofNat off) ty)
    (hss1 : readNatField? tags m1 (.ptr dw.stBid 0) "internal_state" "strstart" = some ss)
    (hbs2 : readIntField? tags m2 (.ptr dw.stBid 0) "internal_state" "block_start" = some (ss : Int))
    (hlvl : readIntField? tags m1 (.ptr dw.stBid 0) "internal_state" "level" = some lvl) (hlvl0 : 0 < lvl)
    (hlf : ∃ lf, readIntField? tags m1 (.ptr dw.stBid 0) "internal_state" "last_flush" = some lf ∧ lf ≠ -2) :
    DeflateStateInvM7 tags gEnv m2 (.ptr sb soff) dw := by
  have hn : ∀ fld, fld ≠ "block_start" →
      readNatField? tags m2 (.ptr dw.stBid 0) "internal_state" fld =
        readNatField? tags m1 (.ptr dw.stBid 0) "internal_state" fld :=
    fun fld hf => by unfold readNatField?; rw [hrf fld hf]
  have hi : ∀ fld, fld ≠ "block_start" →
      readIntField? tags m2 (.ptr dw.stBid 0) "internal_state" fld =
        readIntField? tags m1 (.ptr dw.stBid 0) "internal_state" fld :=
    fun fld hf => by unfold readIntField?; rw [hrf fld hf]
  have hzs : ∀ fld, readField? tags m2 (.ptr sb soff) "z_stream_s" fld =
      readField? tags m1 (.ptr sb soff) "z_stream_s" fld := fun _ => readField?_congr_block tags hsb
  -- `block_start` in `m1` (for the lazy-match clause)
  obtain ⟨bs1, hbs1⟩ : ∃ bs1, readIntField? tags m1 (.ptr dw.stBid 0) "internal_state" "block_start" = some bs1 := by
    rcases hinv.1.2.2.2.2.2.2.2.2.2.2.2.2.1 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      bsS, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, q1, _⟩
    exact ⟨bsS, q1⟩
  rcases hinv with ⟨hcore, ⟨hbi, hgz, hmatch⟩, hstrict, _⟩
  rcases hcore with ⟨hnd, _hhst, hs1, hs2, hs3, hop, had, hstrm_f, hstat, hwrap, hgz0, hsc,
    hw, hpbuf, hdesc, htr, hlt, hdt, hblt, hblc, hdep, hchain, hsym⟩
  refine ⟨⟨hnd, hst2, (hzs _).trans hs1, (hzs _).trans hs2, (hzs _).trans hs3,
    by rw [hzs]; exact hop, by unfold readNatField? at had ⊢; rw [hzs]; exact had,
    (hrf "strm" (by decide)).trans hstrm_f,
    by rw [hi "status" (by decide)]; exact hstat,
    by rw [hi "wrap" (by decide)]; exact hwrap,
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
      have e5 : p5 = ss := Option.some.inj (q5.symm.trans hss1)
      subst e5
      exact ⟨(p5 : Int), p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14, p15, wblk1,
        hbs2, (hn "match_length" (by decide)).trans q2,
        (hn "prev_match" (by decide)).trans q3, (hi "match_available" (by decide)).trans q4,
        (hn "strstart" (by decide)).trans q5, (hn "match_start" (by decide)).trans q6,
        (hn "lookahead" (by decide)).trans q7, (hn "prev_length" (by decide)).trans q8,
        (hn "max_chain_length" (by decide)).trans q9, (hn "max_lazy_match" (by decide)).trans q10,
        (hn "good_match" (by decide)).trans q11, (hi "nice_match" (by decide)).trans q12,
        (hn "insert" (by decide)).trans q13, (hi "slid" (by decide)).trans q14,
        (hn "high_water" (by decide)).trans q15,
        c1, c2, c3, c4, by omega, by omega, c7, c8, c9, c10, c11, c12, hwin ▸ hmwb1, hbytes1⟩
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
  · intro st bv h1 h2
    rw [hi "status" (by decide)] at h1; rw [hi "bi_valid" (by decide)] at h2; exact hbi st bv h1 h2
  · intro hz st h1
    rw [hrf "gzhead" (by decide)] at hz; rw [hi "status" (by decide)] at h1; exact hgz hz st h1
  · intro ml ma lk lv sg lf bs ss' ins f1 f2 f3 f4 f5 f6 f7 f8 f9
    rw [hn "match_length" (by decide)] at f1; rw [hi "match_available" (by decide)] at f2
    rw [hn "lookahead" (by decide)] at f3; rw [hi "level" (by decide)] at f4
    rw [hi "strategy" (by decide)] at f5; rw [hi "last_flush" (by decide)] at f6
    rw [hn "strstart" (by decide)] at f8; rw [hn "insert" (by decide)] at f9
    have hm := hmatch ml ma lk lv sg lf bs1 ss' ins f1 f2 f3 f4 f5 f6 hbs1 f8 f9
    have ebs := Option.some.inj (hbs2.symm.trans f7)
    have ess := Option.some.inj (hss1.symm.trans f8)
    refine ⟨hm.1, fun h => ?_, hm.2.2⟩
    obtain ⟨a, b, c, d, _⟩ := hm.2.1 h
    exact ⟨a, b, c, d, by omega⟩
  · intro lv mt hs ws ss' ins f1 f2 f3 f4 f5 f6
    rw [hi "level" (by decide)] at f1; rw [hn "matches" (by decide)] at f2
    rw [hn "hash_size" (by decide)] at f3; rw [hn "w_size" (by decide)] at f4
    rw [hn "strstart" (by decide)] at f5; rw [hn "insert" (by decide)] at f6
    obtain ⟨hh1, hh2⟩ := hstrict lv mt hs ws ss' ins f1 f2 f3 f4 f5 f6
    refine ⟨fun ho i hi' => ?_, fun ha => (hh2 ha).congr_blocks hhd hprv⟩
    obtain ⟨hv, hrv', hlt2⟩ := hh1 ho i hi'
    exact ⟨hv, by rw [readVal_eq_of_blocks_eq tags hhd]; exact hrv', hlt2⟩
  · intro lk lv lf bs ss' f1 f2 f3 f4 f5
    rw [hi "level" (by decide)] at f2; rw [hi "last_flush" (by decide)] at f3
    obtain ⟨lf0, hlf0, hne⟩ := hlf
    have elv := Option.some.inj (hlvl.symm.trans f2)
    have elf := Option.some.inj (hlf0.symm.trans f3)
    exact ⟨fun h0 => absurd h0 (by omega), fun h2 => absurd h2 (by omega)⟩

end Zlib.Proof

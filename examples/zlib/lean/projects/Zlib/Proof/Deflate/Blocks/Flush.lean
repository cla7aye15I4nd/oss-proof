import Zlib.Proof.Deflate.Blocks.Tally

/-!
# The `FLUSH_BLOCK` / `FLUSH_BLOCK_ONLY` macro at the predicate level (`Zlib.Proof.DeflateBlocksFlush`)

`FLUSH_BLOCK_ONLY(s, last)` (`Zlib/Code/deflate.c.lean:1135`) expands to
1. `_tr_flush_block(s, block_start >= 0 ? &window[block_start] : NULL, strstart - block_start, last)`,
2. `s->block_start = s->strstart`,
3. `flush_pending(s->strm)`,
and `FLUSH_BLOCK(s, last)` adds `if (s->strm->avail_out == 0) { if (!last) return need_more;
if (s->pending != 0 || s->wrap != 0) return finish_started; }`.

* Step 1's precondition: `flushBlock_trFlushBlockPre` (`DeflateBlocksSpec`).
* Step 3's precondition from step 1's frozen post and step 2's write: `flushBlock_flushPendingPre2`.
* After step 3, when the macro falls through (`avail_out ≠ 0`): `flushBlock_after` gives
  `pending = 0`, `pending_out = pending_buf`, the invariant, and the unchanged state fields
  (in particular `sym_next = 0` from step 1 and `block_start = strstart` from step 2).

Additional discrepancy (M7, `deflate_slow` only): its literal branch runs `FLUSH_BLOCK_ONLY(s, 0)`
(`Zlib/Code/deflate.c.lean:1400`) while `match_available = 1`; step 2 then makes `block_start = strstart`,
violating the `DeflateBaseRestExtra` clause `match_available = 1 → block_start < strstart`
(restored only by the following `s->strstart++`). So `FlushPendingPre`/`FlushPendingPre2`, which demand
the full `DeflateStateInv`, cannot be established at that call site; `flush_pending` needs a weaker
invariant there (it never reads the lazy-match fields).
-/

namespace Zlib.Proof

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate

theorem typedCell_of_meta_bl {tags : TypeEnv} {m m' : Mem} {b : BlockId} {off : Int64} {ty : CTy}
    (hmeta : PreservesBlockMeta m m' b) (htc : TypedCell tags m (.ptr b off) ty) :
    TypedCell tags m' (.ptr b off) ty := by
  rcases htc with ⟨_, _, blk, hp, hb, hperm, hin, hal⟩; cases hp
  obtain ⟨blk', hb', hsz, hal', hperm', _, hbase⟩ := hmeta blk hb
  refine ⟨b, off, blk', rfl, hb', hperm'.trans hperm, ?_, ?_⟩
  · simp only [Mem.inBounds, hsz] at hin ⊢; exact hin
  · simp only [Mem.isAligned, hbase] at hal ⊢; exact hal

/-- The owned blocks of a live stream are determined by `state`: two `DeflateStateInvCore` witnesses
with the same `stBid` coincide (`window`, `prev`, `head`, `pending_buf` fields pin the rest). -/
theorem deflateWitness_eq_of_core {tags : TypeEnv} {gEnv : Env} {m : Mem} {p p' : Val}
    {dw dw' : DeflateWitness} (h : DeflateStateInvCore tags gEnv m p dw)
    (h' : DeflateStateInvCore tags gEnv m p' dw') (hst : dw.stBid = dw'.stBid) : dw = dw' := by
  obtain ⟨st, win, prv, hd, pb⟩ := dw
  obtain ⟨st', win', prv', hd', pb'⟩ := dw'
  simp only at hst; subst hst
  rcases h.2.2.2.2.2.2.2.2.2.2.2.2.1 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hw, _, hp, _, _, _,
    ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hh, _⟩, _⟩
  rcases h'.2.2.2.2.2.2.2.2.2.2.2.2.1 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hw', _, hp', _, _, _,
    ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hh', _⟩, _⟩
  rcases h.2.2.2.2.2.2.2.2.2.2.2.2.2.1 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hpb, _⟩
  rcases h'.2.2.2.2.2.2.2.2.2.2.2.2.2.1 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hpb', _⟩
  have e1 := hw.symm.trans hw'
  have e2 := hp.symm.trans hp'
  have e3 := hh.symm.trans hh'
  have e4 := hpb.symm.trans hpb'
  simp only [Option.some.injEq, Val.ptr.injEq, and_true] at e1 e2 e3 e4
  subst e1 e2 e3 e4
  rfl

theorem deflateWitness_eq_of_inv {tags : TypeEnv} {gEnv : Env} {m : Mem} {p p' : Val}
    {dw dw' : DeflateWitness} (h : DeflateStateInv tags gEnv m p dw)
    (h' : DeflateStateInv tags gEnv m p' dw') (hst : dw.stBid = dw'.stBid) : dw = dw' :=
  deflateWitness_eq_of_core h.1 h'.1 hst

/-- `FLUSH_BLOCK_ONLY`, steps 1-2 → 3: after `_tr_flush_block` (frozen post, `m → m1`) and the
`block_start` write (`m1 → m2`, touching only that field of the state, keeping the invariant), the call
`flush_pending(s->strm)` satisfies the (proved, corrected) `FlushPendingPre2`. -/
theorem flushBlock_flushPendingPre2 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m m1 m2 : Mem} {os : OSState} {sb : BlockId} {soff : Int64} {dw : DeflateWitness}
    {nO : Val} {aO : Nat} {bufPtr : Val}
    {storedLen : BitVec IntKind.u64.bits} {last : BitVec IntKind.i32.bits}
    (hinv : DeflateStateInv prog.tags gEnv m (.ptr sb soff) dw)
    (htc : TypedCell prog.tags m (.ptr sb soff) (.structTy "z_stream_s"))
    (hsb : sb ∉ dw.ownedList)
    (hacc : StreamAccumulatorsInit prog.tags m (.ptr sb soff))
    (r_no : readField? prog.tags m (.ptr sb soff) "z_stream_s" "next_out" = some nO)
    (r_ao : readNatField? prog.tags m (.ptr sb soff) "z_stream_s" "avail_out" = some aO)
    (hout : aO = 0 ∨ (Writable m nO aO ∧ DisjointFrom nO (fun b => b ∈ dw.ownedList ∨ b = sb)))
    (hpost : FrozenTrFlushBlockPost prog gEnv m0 os0 m os
      [.ptr dw.stBid 0, bufPtr, .int .u64 storedLen, .int .i32 last] .void m1 os)
    (hlib2 : LibGlobalsOk prog gEnv m0 os0 m2 os)
    (hinv2 : DeflateStateInv prog.tags gEnv m2 (.ptr sb soff) dw)
    (hm2 : ∀ b, b ≠ dw.stBid → m2.blocks b = m1.blocks b)
    (hm2f : ∀ fld, fld ≠ "block_start" →
      readField? prog.tags m2 (.ptr dw.stBid 0) "internal_state" fld =
        readField? prog.tags m1 (.ptr dw.stBid 0) "internal_state" fld) :
    FlushPendingPre2 prog gEnv m0 os0 m2 os [.ptr sb soff] := by
  rcases hpost with ⟨⟨_, _, _, sP, bP, sL, lt, strmP, sb', soff', dw', hargs, hsp, hstrm, hinv0', _, hacc1,
    hsn1, _, hzs1, hpres1, hfp1, _, _⟩, _⟩
  subst hsp hstrm
  have hst' : dw.stBid = dw'.stBid := by
    have e := (List.cons.inj hargs).1
    injection e with e1
  have hdw := deflateWitness_eq_of_inv hinv hinv0' hst'
  subst hdw
  have e3 := hinv.1.2.2.2.2.2.2.2.1.symm.trans hinv0'.1.2.2.2.2.2.2.2.1
  simp only [Option.some.injEq, Val.ptr.injEq] at e3
  obtain ⟨rfl, rfl⟩ := e3
  have hsb' := hsb
  simp only [DeflateWitness.ownedList, List.mem_cons, List.not_mem_nil, or_false, not_or] at hsb'
  have hm2sb : m2.blocks sb = m1.blocks sb := hm2 sb hsb'.1
  have hzs : ∀ fld, fld ∈ (["next_in", "avail_in", "total_in", "next_out", "avail_out",
      "total_out", "adler", "msg"] : List String) →
      readField? prog.tags m2 (.ptr sb soff) "z_stream_s" fld =
        readField? prog.tags m (.ptr sb soff) "z_stream_s" fld :=
    fun fld hm => (readField?_congr_block _ hm2sb).trans (hzs1 fld hm)
  refine ⟨hlib2, .ptr sb soff, sb, soff, dw, nO, aO, rfl, rfl, ?_, hinv2, ?_, hsb,
    (hzs "next_out" (by simp)).trans r_no,
    by unfold readNatField? at r_ao ⊢; rw [hzs "avail_out" (by simp)]; exact r_ao, ?_, ?_⟩
  · refine typedCell_of_meta_bl (fun blk hb => ?_) htc
    obtain ⟨blk', hb', h1, h2, h3, h4, h5⟩ := hpres1.1 blk hb
    exact ⟨blk', hm2sb.trans hb', h1, h2, h3, h4, h5⟩
  · obtain ⟨t, ht⟩ := (hacc1 hacc).2.1
    exact ⟨t, by rw [readNatField?_congr_block _ hm2sb]; exact ht⟩
  · rcases hout with h0 | ⟨hw, hd⟩
    · exact Or.inl h0
    · refine Or.inr ⟨?_, hd⟩
      obtain ⟨ob, ooff, oblk, rfl, hob, hperm, hin⟩ := hw
      have hob_n := hd ob rfl
      simp only [DeflateWitness.ownedList, List.mem_cons, List.not_mem_nil, or_false, not_or] at hob_n
      have h1 : m1.blocks ob = m.blocks ob :=
        hfp1.1 ob (by simp [hob]) (by
          rintro (h | h | h)
          · exact hob_n.2 h
          · exact hob_n.1.1 h
          · exact hob_n.1.2.2.2.2 h)
      exact ⟨ob, ooff, oblk, rfl, ((hm2 ob hob_n.1.1).trans h1).trans hob, hperm, hin⟩
  · intro _ _ _
    have := hm2f "sym_next" (by decide)
    unfold readNatField? at hsn1 ⊢
    rw [this]; exact hsn1

/-- `FLUSH_BLOCK`, fall-through case (`avail_out ≠ 0` after `flush_pending`): the pending buffer is
drained (`pending = 0`, `pending_out = pending_buf`), the invariant holds, and every state field other
than `pending`, `pending_out`, `bi_buf`, `bi_valid` is as after step 2. -/
theorem flushBlock_after {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m2 m3 : Mem} {os : OSState} {sb : BlockId} {soff : Int64} {dw : DeflateWitness} {aO3 : Nat}
    (hpost : FrozenFlushPendingPost prog gEnv m0 os0 m2 os [.ptr sb soff] .void m3 os)
    (hinv2 : DeflateStateInv prog.tags gEnv m2 (.ptr sb soff) dw)
    (hao3 : readNatField? prog.tags m3 (.ptr sb soff) "z_stream_s" "avail_out" = some aO3)
    (hpos : 0 < aO3) :
    DeflateStateInv prog.tags gEnv m3 (.ptr sb soff) dw ∧
    readNatField? prog.tags m3 (.ptr dw.stBid 0) "internal_state" "pending" = some 0 ∧
    readField? prog.tags m3 (.ptr dw.stBid 0) "internal_state" "pending_out" = some (.ptr dw.pbufBid 0) ∧
    (∀ fld, fld ∉ (["pending", "pending_out", "bi_buf", "bi_valid"] : List String) →
      readField? prog.tags m3 (.ptr dw.stBid 0) "internal_state" fld =
        readField? prog.tags m2 (.ptr dw.stBid 0) "internal_state" fld) := by
  rcases hpost with ⟨⟨_, _, _, strmPtr, sb', soff', dw', nO, nO', aO, aO', pd, pd', bv, bv', hargs, hstrm,
    hinv2', hinv3', _, _, hint, _, _, _, r_ao', _, r_pd', _, _, _, _, hrest⟩, _⟩
  subst hstrm
  have e0 : Val.ptr sb soff = .ptr sb' soff' := List.head_eq_of_cons_eq hargs
  simp only [Val.ptr.injEq] at e0
  obtain ⟨rfl, rfl⟩ := e0
  have hst := hinv2.1.2.2.1.symm.trans hinv2'.1.2.2.1
  simp only [Option.some.injEq, Val.ptr.injEq, and_true] at hst
  have hdw := deflateWitness_eq_of_inv hinv2 hinv2' hst
  subst hdw
  have ea : aO' = aO3 := Option.some.inj (r_ao'.symm.trans hao3)
  subst ea
  dsimp only at hrest
  obtain ⟨h1, h2, h3, _⟩ := hrest
  have hpd : pd' = 0 := by omega
  subst hpd
  exact ⟨hinv3', r_pd', h3 rfl, hint⟩

end Zlib.Proof

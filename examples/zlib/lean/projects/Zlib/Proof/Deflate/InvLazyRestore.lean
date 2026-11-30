import Zlib.Proof.Core.FrozenSpecsLazy
import Zlib.Proof.Deflate.InvLazyLemmasBase

/-!
# Restoring the full deflate invariant from the Lazy one (`Zlib.Proof.DeflateInvLazyRestore`)

`DeflateStateInvLazy` at `m'` becomes the full `DeflateStateInv` at `m'` when the full invariant's two
relaxed sub-clauses held at an earlier memory `m` and the fields / blocks they read are unchanged
(`DeflateStateInvLazy.toFull`). Used to discharge the frozen-post conjunct of the relaxed callee
contracts (`FrozenCallSpec.dominate`).
-/

namespace Zlib.Proof

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec

/-- The lazy distance clause (b) of `DeflateStateInvCore`, stated on its own. -/
def DeflateDistOk (tags : TypeEnv) (m : Mem) (dw : DeflateWitness) : Prop :=
  let s : Val := .ptr dw.stBid 0
  ∀ matchAvail matchLen strstart matchStart wsize,
    readIntField? tags m s "internal_state" "match_available" = some matchAvail →
    readNatField? tags m s "internal_state" "match_length" = some matchLen →
    readNatField? tags m s "internal_state" "strstart" = some strstart →
    readNatField? tags m s "internal_state" "match_start" = some matchStart →
    readNatField? tags m s "internal_state" "w_size" = some wsize →
    (matchAvail = 1 ∧ 3 ≤ matchLen →
      let d := (BitVec.ofNat 32 strstart - 1#32 - BitVec.ofNat 32 matchStart).toNat
      1 ≤ d ∧ d ≤ wsize - 262)

theorem DeflateStateInvCore.toDistOk {tags : TypeEnv} {gEnv : Env} {m : Mem} {strmPtr : Val}
    {dw : DeflateWitness} (h : DeflateStateInvCore tags gEnv m strmPtr dw) :
    DeflateDistOk tags m dw := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _,
    ⟨wbits, wsize, wmask, winSize, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, w14, w15,
      w16,
      ⟨blockStart, matchLen, prevMatch, matchAvail, strstart, matchStart, lookahead, prevLen,
        maxChain, maxLazy, goodMatch, niceMatch, insert, slid, highWater, wblk,
        r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15,
        q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, hd, q12, q13⟩⟩, _⟩ := h
  intro ma ml ss ms ws e1 e2 e3 e4 e5 hc
  have a1 : ma = matchAvail := Option.some.inj (e1.symm.trans r4)
  have a2 : ml = matchLen := Option.some.inj (e2.symm.trans r2)
  have a3 : ss = strstart := Option.some.inj (e3.symm.trans r5)
  have a4 : ms = matchStart := Option.some.inj (e4.symm.trans r6)
  have a5 : ws = wsize := Option.some.inj (e5.symm.trans w2)
  subst a1 a2 a3 a4 a5
  exact hd hc

theorem DeflateDistOk.of_fields {tags : TypeEnv} {m1 m2 : Mem} {dw : DeflateWitness}
    (hf : ∀ fld, fld ∈ (["match_available", "match_length", "strstart", "match_start", "w_size"] : List String) →
      readField? tags m2 (.ptr dw.stBid 0) "internal_state" fld =
        readField? tags m1 (.ptr dw.stBid 0) "internal_state" fld)
    (h : DeflateDistOk tags m1 dw) : DeflateDistOk tags m2 dw := by
  intro ma ml ss ms ws e1 e2 e3 e4 e5
  unfold readIntField? at e1; unfold readNatField? at e2 e3 e4 e5
  rw [hf "match_available" (by simp)] at e1; rw [hf "match_length" (by simp)] at e2
  rw [hf "strstart" (by simp)] at e3; rw [hf "match_start" (by simp)] at e4
  rw [hf "w_size" (by simp)] at e5
  exact h ma ml ss ms ws e1 e2 e3 e4 e5

theorem DeflateStateInvCoreLazy.toCore {tags : TypeEnv} {gEnv : Env} {m : Mem} {strmPtr : Val}
    {dw : DeflateWitness} (h : DeflateStateInvCoreLazy tags gEnv m strmPtr dw)
    (hd : DeflateDistOk tags m dw) : DeflateStateInvCore tags gEnv m strmPtr dw := by
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12,
    ⟨wbits, wsize, wmask, winSize, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, w14, w15,
      w16,
      ⟨blockStart, matchLen, prevMatch, matchAvail, strstart, matchStart, lookahead, prevLen,
        maxChain, maxLazy, goodMatch, niceMatch, insert, slid, highWater, wblk,
        r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15,
        q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, _, q12, q13⟩⟩,
    rest⟩ := h
  exact ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12,
    ⟨wbits, wsize, wmask, winSize, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, w14, w15,
      w16,
      ⟨blockStart, matchLen, prevMatch, matchAvail, strstart, matchStart, lookahead, prevLen,
        maxChain, maxLazy, goodMatch, niceMatch, insert, slid, highWater, wblk,
        r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15,
        q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11,
        hd matchAvail matchLen strstart matchStart wsize r4 r2 r5 r6 w2, q12, q13⟩⟩,
    rest⟩

theorem DeflateStrictHeadCore.of_fields {tags : TypeEnv} {m1 m2 : Mem} {dw : DeflateWitness}
    (hf : ∀ fld, fld ∈ (["level", "matches", "hash_size", "w_size", "strstart", "insert"] : List String) →
      readField? tags m2 (.ptr dw.stBid 0) "internal_state" fld =
        readField? tags m1 (.ptr dw.stBid 0) "internal_state" fld)
    (hhd : m2.blocks dw.headBid = m1.blocks dw.headBid)
    (hprv : m2.blocks dw.prevBid = m1.blocks dw.prevBid)
    (h : DeflateStrictHeadCore tags m1 dw) : DeflateStrictHeadCore tags m2 dw := by
  intro lv mt hs ws ss ins f1 f2 f3 f4 f5 f6
  unfold readIntField? at f1; unfold readNatField? at f2 f3 f4 f5 f6
  rw [hf "level" (by simp)] at f1; rw [hf "matches" (by simp)] at f2
  rw [hf "hash_size" (by simp)] at f3; rw [hf "w_size" (by simp)] at f4
  rw [hf "strstart" (by simp)] at f5; rw [hf "insert" (by simp)] at f6
  obtain ⟨hh1, hh2⟩ := h lv mt hs ws ss ins f1 f2 f3 f4 f5 f6
  refine ⟨fun ho i hi => ?_, fun ha => (hh2 ha).congr_blocks hhd hprv⟩
  obtain ⟨hv, hrv, hlt⟩ := hh1 ho i hi
  exact ⟨hv, by rw [readVal_eq_of_blocks_eq tags hhd]; exact hrv, hlt⟩

/-- `internal_state` fields read by the two relaxed sub-clauses. -/
def lazyClauseFields : List String :=
  ["level", "matches", "hash_size", "w_size", "strstart", "insert",
   "match_available", "match_length", "match_start"]

/-- Full invariant at `m'` from the Lazy one at `m'`, the full core and strict head bound at `m`,
and unchanged `lazyClauseFields` / `head` / `prev`. -/
theorem DeflateStateInvLazy.toFull {tags : TypeEnv} {gEnv : Env} {m m' : Mem} {strmPtr strmPtr0 : Val}
    {dw : DeflateWitness}
    (hL : DeflateStateInvLazy tags gEnv m' strmPtr dw)
    (hC : DeflateStateInvCore tags gEnv m strmPtr0 dw)
    (hS : DeflateStrictHeadCore tags m dw)
    (hf : ∀ fld, fld ∈ lazyClauseFields →
      readField? tags m' (.ptr dw.stBid 0) "internal_state" fld =
        readField? tags m (.ptr dw.stBid 0) "internal_state" fld)
    (hhd : m'.blocks dw.headBid = m.blocks dw.headBid)
    (hprv : m'.blocks dw.prevBid = m.blocks dw.prevBid) :
    DeflateStateInv tags gEnv m' strmPtr dw := by
  refine ⟨hL.1.toCore (hC.toDistOk.of_fields fun fld hm => hf fld ?_), hL.2.1,
    ⟨hS.of_fields (fun fld hm => hf fld ?_) hhd hprv, hL.2.2.1.2⟩, hL.2.2.2⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    simp only [lazyClauseFields, List.mem_cons, List.not_mem_nil, or_false]
    rcases hm with h | h | h | h | h <;> simp [h]
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    simp only [lazyClauseFields, List.mem_cons, List.not_mem_nil, or_false]
    rcases hm with h | h | h | h | h | h <;> simp [h]

/-- Two witnesses of the same `internal_state` block in one memory agree (and so do the stream
pointers), the first under the Lazy core, the second under the full core. -/
theorem DeflateStateInvCoreLazy.witness_eq {tags : TypeEnv} {gEnv : Env} {m : Mem}
    {p p' : Val} {dw dw' : DeflateWitness}
    (h : DeflateStateInvCoreLazy tags gEnv m p dw) (h' : DeflateStateInvCore tags gEnv m p' dw')
    (hst : dw.stBid = dw'.stBid) : dw = dw' ∧ p = p' := by
  obtain ⟨_, _, _, _, _, _, _, hs, _, _, _, _,
    ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hw, _, hpv, _, _, _,
      ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hh, _⟩, _⟩,
    ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hpb, _⟩, _⟩ := h
  obtain ⟨_, _, _, _, _, _, _, hs', _, _, _, _,
    ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hw', _, hpv', _, _, _,
      ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hh', _⟩, _⟩,
    ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hpb', _⟩, _⟩ := h'
  rw [← hst] at hs' hw' hpv' hh' hpb'
  have e1 := Option.some.inj (hw.symm.trans hw'); injection e1 with e1 _
  have e2 := Option.some.inj (hpv.symm.trans hpv'); injection e2 with e2 _
  have e3 := Option.some.inj (hh.symm.trans hh'); injection e3 with e3 _
  have e4 := Option.some.inj (hpb.symm.trans hpb'); injection e4 with e4 _
  refine ⟨?_, Option.some.inj (hs.symm.trans hs')⟩
  cases dw; cases dw'
  simp only at hst e1 e2 e3 e4
  subst hst e1 e2 e3 e4; rfl

/-- Two witnesses of the same `internal_state` block in one memory agree (and so do the stream
pointers), the first under the Lazy core, the second also under the Lazy core. -/
theorem DeflateStateInvCoreLazy.witness_eq' {tags : TypeEnv} {gEnv : Env} {m : Mem}
    {p p' : Val} {dw dw' : DeflateWitness}
    (h : DeflateStateInvCoreLazy tags gEnv m p dw) (h' : DeflateStateInvCoreLazy tags gEnv m p' dw')
    (hst : dw.stBid = dw'.stBid) : dw = dw' ∧ p = p' := by
  obtain ⟨_, _, _, _, _, _, _, hs, _, _, _, _,
    ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hw, _, hpv, _, _, _,
      ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hh, _⟩, _⟩,
    ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hpb, _⟩, _⟩ := h
  obtain ⟨_, _, _, _, _, _, _, hs', _, _, _, _,
    ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hw', _, hpv', _, _, _,
      ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hh', _⟩, _⟩,
    ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hpb', _⟩, _⟩ := h'
  rw [← hst] at hs' hw' hpv' hh' hpb'
  have e1 := Option.some.inj (hw.symm.trans hw'); injection e1 with e1 _
  have e2 := Option.some.inj (hpv.symm.trans hpv'); injection e2 with e2 _
  have e3 := Option.some.inj (hh.symm.trans hh'); injection e3 with e3 _
  have e4 := Option.some.inj (hpb.symm.trans hpb'); injection e4 with e4 _
  refine ⟨?_, Option.some.inj (hs.symm.trans hs')⟩
  cases dw; cases dw'
  simp only at hst e1 e2 e3 e4
  subst hst e1 e2 e3 e4; rfl

theorem DeflateStateInvCore.head_prev_ne {tags : TypeEnv} {gEnv : Env} {m : Mem} {p : Val}
    {dw : DeflateWitness} (h : DeflateStateInvCore tags gEnv m p dw) :
    dw.headBid ≠ dw.stBid ∧ dw.headBid ≠ dw.pbufBid ∧ dw.prevBid ≠ dw.stBid ∧ dw.prevBid ≠ dw.pbufBid := by
  have hnd := h.1
  simp only [DeflateWitness.ownedList] at hnd
  refine ⟨fun e => ?_, fun e => ?_, fun e => ?_, fun e => ?_⟩ <;> rw [e] at hnd <;> simp at hnd

/-- `head` / `prev` blocks are untouched by a `FramePreserved` step whose allowed set excludes them. -/
theorem DeflateStateInvCore.head_prev_of_frame {tags : TypeEnv} {gEnv : Env} {m m' : Mem} {p : Val}
    {dw : DeflateWitness} {S : BlockSet} (h : DeflateStateInvCore tags gEnv m p dw)
    (hfp : FramePreserved m m' S) (hh : ¬ S dw.headBid) (hp : ¬ S dw.prevBid) :
    m'.blocks dw.headBid = m.blocks dw.headBid ∧ m'.blocks dw.prevBid = m.blocks dw.prevBid := by
  obtain ⟨hb, hhb, _⟩ := h.owned_heap dw.headBid (by simp [DeflateWitness.ownedList])
  obtain ⟨pb, hpb, _⟩ := h.owned_heap dw.prevBid (by simp [DeflateWitness.ownedList])
  exact ⟨hfp.1 _ (by rw [hhb]; rfl) hh, hfp.1 _ (by rw [hpb]; rfl) hp⟩

theorem DeflateStateInvCoreLazy.head_prev_ne {tags : TypeEnv} {gEnv : Env} {m : Mem} {p : Val}
    {dw : DeflateWitness} (h : DeflateStateInvCoreLazy tags gEnv m p dw) :
    dw.headBid ≠ dw.stBid ∧ dw.headBid ≠ dw.pbufBid ∧ dw.prevBid ≠ dw.stBid ∧ dw.prevBid ≠ dw.pbufBid := by
  have hnd := h.1
  simp only [DeflateWitness.ownedList] at hnd
  refine ⟨fun e => ?_, fun e => ?_, fun e => ?_, fun e => ?_⟩ <;> rw [e] at hnd <;> simp at hnd

/-- `head` / `prev` blocks are untouched by a `FramePreserved` step whose allowed set excludes them
(Lazy core version). -/
theorem DeflateStateInvCoreLazy.head_prev_of_frame {tags : TypeEnv} {gEnv : Env} {m m' : Mem} {p : Val}
    {dw : DeflateWitness} {S : BlockSet} (h : DeflateStateInvCoreLazy tags gEnv m p dw)
    (hfp : FramePreserved m m' S) (hh : ¬ S dw.headBid) (hp : ¬ S dw.prevBid) :
    m'.blocks dw.headBid = m.blocks dw.headBid ∧ m'.blocks dw.prevBid = m.blocks dw.prevBid := by
  obtain ⟨hb, hhb, _⟩ := h.owned_heap dw.headBid (by simp [DeflateWitness.ownedList])
  obtain ⟨pb, hpb, _⟩ := h.owned_heap dw.prevBid (by simp [DeflateWitness.ownedList])
  exact ⟨hfp.1 _ (by rw [hhb]; rfl) hh, hfp.1 _ (by rw [hpb]; rfl) hp⟩

end Zlib.Proof

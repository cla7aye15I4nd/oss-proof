import Zlib.Proof.Deflate.Blocks.Slow.S2U

/-!
# `deflate_slow` lazy-literal flush: composing the arm's step (`Zlib.Proof.DeflateBlocksSlowS2R`)

`dbS2_stepComp`: the loop-head memory `m` (full invariant) to the post-tally memory `m4` (owned blocks only),
the relaxed `FLUSH_BLOCK_ONLY` step `m4 → m3` (`dbS2_StepL`), and `strstart++; lookahead--` (`m3 → m7`, state
block only, full invariant at `m7`) compose to a `DeflateBlockStep m → m7`.
-/

namespace Zlib.Proof

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate
open Zlib.Proof.TreesBuild

theorem dbS2_le_eq {m m' : Mem} {os : OSState} {S : BlockId → Prop}
    (h : LocalEffect m m' os os [] S (fun _ => False) (fun _ => False)) {b : BlockId}
    (hs : (m.blocks b).isSome = true) (hb : ¬ S b) : m'.blocks b = m.blocks b :=
  h.2.2.1 b hs (touchesBlock_nil _) hb id

theorem dbS2_stepComp {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m m4 m3 m7 : Mem} {os : OSState} {flush : BitVec IntKind.i32.bits} {sb : BlockId} {soff : Int64}
    {dw : DeflateWitness} {P : Nat → Prop}
    (hinv : DeflateStateInv prog.tags gEnv m (.ptr sb soff) dw)
    (hinv4 : DeflateStateInvLazy prog.tags gEnv m4 (.ptr sb soff) dw)
    (hinv7 : DeflateStateInv prog.tags gEnv m7 (.ptr sb soff) dw)
    (hsb : sb ∉ dw.ownedList) (hsb4 : m4.blocks sb = m.blocks sb)
    (heff4 : LocalEffect m m4 os os [] (fun b => b = dw.stBid ∨ b = dw.pbufBid ∨ b = dw.headBid ∨ b = dw.prevBid)
      (fun _ => False) (fun _ => False))
    (hF4 : ∀ fld, fld ∈ (["level", "strategy", "wrap", "status", "gzhead", "gzindex", "method",
        "last_flush"] : List String) →
      readField? prog.tags m4 (.ptr dw.stBid 0) "internal_state" fld =
        readField? prog.tags m (.ptr dw.stBid 0) "internal_state" fld)
    (hsl : dbS2_StepL prog gEnv m0 os0 m4 os [.ptr dw.stBid 0, .int .i32 flush] m3)
    (hIn : ∀ fld, fld ∈ (["next_in", "avail_in"] : List String) →
      readField? prog.tags m3 (.ptr sb soff) "z_stream_s" fld = readField? prog.tags m4 (.ptr sb soff) "z_stream_s" fld)
    (hbm : BlkMut m3 m7 dw.stBid P)
    (hP : ∀ fld, fld ∈ (["level", "strategy", "wrap", "status", "gzhead", "gzindex", "method",
        "last_flush"] : List String) →
      readField? prog.tags m7 (.ptr dw.stBid 0) "internal_state" fld =
        readField? prog.tags m3 (.ptr dw.stBid 0) "internal_state" fld)
    (hdisj : ∀ nO aO, readField? prog.tags m (.ptr sb soff) "z_stream_s" "next_out" = some nO →
      readNatField? prog.tags m (.ptr sb soff) "z_stream_s" "avail_out" = some aO →
      aO = 0 ∨ (Writable m nO aO ∧ DisjointFrom nO (fun b => b ∈ dw.ownedList ∨ b = sb)))
    (hErrSt : os.errnoBlk ∉ dw.ownedList)
    (hem : ∀ aI, (deflateEmitTuple prog.tags m7 dw aI flush.toInt).1 < (deflateEmitTuple prog.tags m dw aI flush.toInt).1) :
    DeflateBlockStep prog gEnv m0 os0 m os [.ptr dw.stBid 0, .int .i32 flush] m7 := by
  rcases hsl with ⟨hlib3, flush', sb', soff', dw', nI, nI', nO, nO', aI, aI', aO, aO', hargs, hinvA, hinvB, hacc, hmsg,
    r_ni, r_ai, r_no, r_ao, r_ni', r_ai', r_no', r_ao', hai, hao, hni, hni', hno, hno', _, hfl, hpres, hspp, heff⟩
  have e1 : dw'.stBid = dw.stBid ∧ flush' = flush := by
    simp only [List.cons.injEq, Val.ptr.injEq, Val.int.injEq, heq_eq_eq, true_and, and_true] at hargs
    exact ⟨hargs.1.symm, hargs.2.symm⟩
  obtain ⟨e1a, e1b⟩ := e1
  subst flush'
  obtain ⟨hdw, hsp⟩ := DeflateStateInvCoreLazy.witness_eq' hinv4.1 hinvA.1 e1a.symm
  subst hdw
  simp only [Val.ptr.injEq] at hsp
  obtain ⟨rfl, rfl⟩ := hsp
  have hnd := hinv.1.1
  simp only [DeflateWitness.ownedList, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
    not_or] at hnd
  have hsb' := hsb
  simp only [DeflateWitness.ownedList, List.mem_cons, List.not_mem_nil, or_false, not_or] at hsb'
  have hsb7 : m7.blocks sb = m3.blocks sb := hbm.otherEq sb hsb'.1
  have hz : ∀ fld, readField? prog.tags m4 (.ptr sb soff) "z_stream_s" fld =
      readField? prog.tags m (.ptr sb soff) "z_stream_s" fld := fun _ => readField?_congr_block _ hsb4
  have hz7 : ∀ fld, readField? prog.tags m7 (.ptr sb soff) "z_stream_s" fld =
      readField? prog.tags m3 (.ptr sb soff) "z_stream_s" fld := fun _ => readField?_congr_block _ hsb7
  have eaI : aI' = aI := Option.some.inj (r_ai'.symm.trans (by
    unfold readNatField? at r_ai ⊢; rw [hIn "avail_in" (by simp)]; exact r_ai))
  have enI : nI' = nI := Option.some.inj (r_ni'.symm.trans ((hIn "next_in" (by simp)).trans r_ni))
  subst aI' nI'
  obtain ⟨s3, hs3, hk3, _, _, _⟩ := hinvB.1.2.1
  have heff7 := hbm.to_localEffect (os := os) hs3
  have r_no0 : readField? prog.tags m (.ptr sb soff) "z_stream_s" "next_out" = some nO := (hz _).symm.trans r_no
  have r_ao0 : readNatField? prog.tags m (.ptr sb soff) "z_stream_s" "avail_out" = some aO := by
    unfold readNatField? at r_ao ⊢; rw [← hz]; exact r_ao
  have hS4 : ∀ b, (b = dw.stBid ∨ b = dw.pbufBid ∨ b = dw.headBid ∨ b = dw.prevBid) → b ∈ dw.ownedList := by
    rintro b (h | h | h | h) <;> subst h <;> simp [DeflateWitness.ownedList]
  have hheap : ∀ b blk, m.blocks b = some blk → blk.kind = .stack → b ∉ dw.ownedList := by
    intro b blk hb hk hmem
    obtain ⟨b0, hb0, hk0, _⟩ := hinv.1.owned_heap b hmem
    rw [hb0] at hb; cases hb; rw [hk] at hk0; cases hk0
  have hspp4 : StackPostPreserved m m4 (fun _ => False) := by
    refine ⟨heff4.1, fun b blk hb hk => ?_⟩
    have := dbS2_le_eq heff4 (by rw [hb]; rfl) (fun h => hheap b blk hb hk (hS4 b h))
    exact ⟨fun _ => this.trans hb, blk, this.trans hb, hk⟩
  have hspp7 : StackPostPreserved m3 m7 (fun _ => False) := by
    refine ⟨heff7.1, fun b blk hb hk => ?_⟩
    have hne : b ≠ dw.stBid := by rintro rfl; rw [hs3] at hb; cases hb; rw [hk] at hk3; cases hk3
    have := hbm.otherEq b hne
    exact ⟨fun _ => this.trans hb, blk, this.trans hb, hk⟩
  refine ⟨hbm.libGlobalsOk hs3 hk3 hlib3, flush, sb, soff, dw, nI, nI, nO, nO', aI, aI, aO, aO', rfl, hinv, hinv7,
    fun h => (hacc (h.congr_block hsb4)).congr_block hsb7, (hz7 "msg").trans (hmsg.trans (hz "msg")),
    (hz _).symm.trans r_ni, by unfold readNatField? at r_ai ⊢; rw [← hz]; exact r_ai, r_no0, r_ao0,
    (hz7 _).trans r_ni', by unfold readNatField? at r_ai' ⊢; rw [hz7]; exact r_ai',
    (hz7 _).trans r_no', by unfold readNatField? at r_ao' ⊢; rw [hz7]; exact r_ao',
    Nat.le_refl _, hao, fun _ => rfl, fun h => absurd h (Nat.lt_irrefl _), hno, fun hlt => ?_,
    Or.inl (Or.inl (hem aI)), fun fld hm => (hP fld hm).trans ((hfl fld hm).trans (hF4 fld hm)),
    ((PreservesOutsideRange.of_blocks_eq hsb4).trans hpres).trans (PreservesOutsideRange.of_blocks_eq hsb7),
    stackPost_trans_bl (stackPost_trans_bl hspp4 hspp (fun _ h => h.elim) (fun _ h => h)) hspp7
      (fun _ h => h) (fun _ h => h.elim),
    LocalEffect.trans_blocks_noAlloc (LocalEffect.trans_blocks_noAlloc heff4 heff
        (fun b h => Or.inr (Or.inl (hS4 b h))) (fun _ h => h)) heff7 (fun _ h => h)
      (fun b h => Or.inr (Or.inl (by subst h; simp [DeflateWitness.ownedList])))⟩
  obtain ⟨ob, ooff, h1, h2, hR, hPO, hW, hE⟩ := hno' hlt
  subst h1
  obtain ⟨hob, oblk0, hoblk0⟩ : (ob ∉ dw.ownedList ∧ ob ≠ sb) ∧ ∃ oblk, m.blocks ob = some oblk := by
    rcases hdisj _ _ r_no0 r_ao0 with h0 | ⟨⟨b', off', blk', hp', hb', _, _⟩, hd⟩
    · omega
    · have := hd ob rfl; simp only [not_or] at this
      simp only [Val.ptr.injEq] at hp'
      obtain ⟨rfl, rfl⟩ := hp'
      exact ⟨this, blk', hb'⟩
  have hob7 : m7.blocks ob = m3.blocks ob :=
    hbm.otherEq ob (fun h => hob.1 (by subst h; simp [DeflateWitness.ownedList]))
  have hob4 : m4.blocks ob = m.blocks ob := dbS2_le_eq heff4 (by rw [hoblk0]; rfl) (fun h => hob.1 (hS4 ob h))
  refine ⟨ob, ooff, rfl, h2, ?_, ((PreservesOutsideRange.of_blocks_eq hob4).trans hPO).trans
    (PreservesOutsideRange.of_blocks_eq hob7), ?_, fun he => ?_⟩
  · obtain ⟨b', off', blk, hp, hb, hin, hc⟩ := hR
    cases hp
    exact ⟨ob, ooff, blk, rfl, hob7.trans hb, hin, hc⟩
  · rcases hW with h0 | ⟨b', off', blk, hp, hb, hperm, hin⟩
    · exact Or.inl h0
    · rw [h2] at hp; simp only [Val.ptr.injEq] at hp
      obtain ⟨rfl, rfl⟩ := hp
      exact Or.inr ⟨ob, _, blk, h2, hob7.trans hb, hperm, hin⟩
  · have e4 := dbE_errno_of_localEffect heff4 (fun h => hErrSt (hS4 _ h)) he
    exact (hE e4).congr (hbm.otherEq _ (fun h => hErrSt (by rw [h]; simp [DeflateWitness.ownedList])))

end Zlib.Proof

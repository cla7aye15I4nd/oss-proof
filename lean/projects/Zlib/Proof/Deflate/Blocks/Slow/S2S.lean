import Zlib.Proof.Deflate.Blocks.Slow.S2R

/-!
# `deflate_slow` lazy-literal flush: the slow precondition at the re-entry (`Zlib.Proof.DeflateBlocksSlowS2S`)

`dbS2_slowPre_of`: the relaxed re-entry facts after `flush_pending` (`dbS2_FastPreL`, memory `m3`), the two
writes `strstart++; lookahead--` (state block only), the full invariant, the loop extra and M22 at `m7` give
`DeflateSlowPre2` at `m7`.
-/

namespace Zlib.Proof

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate
open Zlib.Proof.TreesBuild

theorem dbS2_slowPre_of {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m3 m7 : Mem} {os : OSState} {flush : BitVec IntKind.i32.bits} {sb : BlockId} {soff : Int64}
    {dw : DeflateWitness} {P : Nat → Prop}
    (hp : dbS2_FastPreL prog gEnv m0 os0 m3 os [.ptr dw.stBid 0, .int .i32 flush])
    (hinv3 : DeflateStateInvLazy prog.tags gEnv m3 (.ptr sb soff) dw)
    (hinv7 : DeflateStateInv prog.tags gEnv m7 (.ptr sb soff) dw)
    (hbm : BlkMut m3 m7 dw.stBid P)
    (hrf : ∀ fld, fld ∉ (["strstart", "lookahead"] : List String) →
      readField? prog.tags m7 (.ptr dw.stBid 0) "internal_state" fld =
        readField? prog.tags m3 (.ptr dw.stBid 0) "internal_state" fld)
    (hx : DeflateBlockLoopExtra prog.tags m7 dw.stBid) (hM22 : dbTF_M22 prog.tags m7 dw.stBid) :
    DeflateSlowPre2 prog gEnv m0 os0 m7 os [.ptr dw.stBid 0, .int .i32 flush] := by
  rcases hp with ⟨⟨hlib, sPtr, flush', strmPtr, sb', soff', dw', nI, nO, aI, aO, hargs, hsp, hstrm, hf0, hf5,
      htc, hinv, hstatus, hti, hto, hlvl_or, hpo, hpend, hsb, hfresh, hm0sb, hsberr,
      r_ni, r_ai, r_no, r_ao, haO, hwr, hdisj, hin_or⟩, sP2, fl2, lvl, hargs2, hlvl, hlvl0⟩
  subst hsp hstrm
  have hA : dw.stBid = dw'.stBid ∧ flush = flush' := by
    simp only [List.cons.injEq, Val.ptr.injEq, Val.int.injEq, heq_eq_eq, true_and, and_true] at hargs
    exact hargs
  obtain ⟨hA1, hA2⟩ := hA
  subst flush'
  obtain ⟨hdw, hsp⟩ := DeflateStateInvCoreLazy.witness_eq' hinv3.1 hinv.1 hA1
  subst hdw
  simp only [Val.ptr.injEq] at hsp
  obtain ⟨rfl, rfl⟩ := hsp
  obtain ⟨rfl, -⟩ := List.cons.inj hargs2
  have hsb' := hsb
  simp only [DeflateWitness.ownedList, List.mem_cons, List.not_mem_nil, or_false, not_or] at hsb'
  have hunch : ∀ b, b ≠ dw.stBid → m7.blocks b = m3.blocks b := fun b h => hbm.otherEq b h
  rcases htc with ⟨_, _, sblk, hpeq, hsblk, hsperm, hsin, hsal⟩; cases hpeq
  have hsb2 : m7.blocks sb = m3.blocks sb := hunch sb hsb'.1
  have hzs : ∀ fld, readField? prog.tags m7 (.ptr sb soff) "z_stream_s" fld =
      readField? prog.tags m3 (.ptr sb soff) "z_stream_s" fld := fun _ => readField?_congr_block _ hsb2
  have hzsN : ∀ fld, readNatField? prog.tags m7 (.ptr sb soff) "z_stream_s" fld =
      readNatField? prog.tags m3 (.ptr sb soff) "z_stream_s" fld := fun _ => readNatField?_congr_block _ hsb2
  have hzsI : ∀ fld, readIntField? prog.tags m7 (.ptr sb soff) "z_stream_s" fld =
      readIntField? prog.tags m3 (.ptr sb soff) "z_stream_s" fld := fun _ => readIntField?_congr_block _ hsb2
  have hn : ∀ fld, fld ∉ (["strstart", "lookahead"] : List String) →
      readNatField? prog.tags m7 (.ptr dw.stBid 0) "internal_state" fld =
        readNatField? prog.tags m3 (.ptr dw.stBid 0) "internal_state" fld :=
    fun fld hf => by unfold readNatField?; rw [hrf fld hf]
  have hi : ∀ fld, fld ∉ (["strstart", "lookahead"] : List String) →
      readIntField? prog.tags m7 (.ptr dw.stBid 0) "internal_state" fld =
        readIntField? prog.tags m3 (.ptr dw.stBid 0) "internal_state" fld :=
    fun fld hf => by unfold readIntField?; rw [hrf fld hf]
  obtain ⟨s3, hs3, hk3, _, _, _⟩ := hinv.1.2.1
  have hwr2 : aO = 0 ∨ Writable m7 nO aO := by
    rcases hwr with h0 | ⟨ob, ooff, oblk, hnOeq, hob, hoperm, hoin⟩
    · exact Or.inl h0
    rcases hdisj with h0 | hdisj
    · exact Or.inl h0
    subst hnOeq
    have hob_n := hdisj ob rfl
    simp only [DeflateWitness.ownedList, List.mem_cons, List.not_mem_nil, or_false, not_or] at hob_n
    exact Or.inr ⟨ob, ooff, oblk, rfl, (hunch ob hob_n.1.1).trans hob, hoperm, hoin⟩
  refine ⟨⟨⟨hbm.libGlobalsOk hs3 hk3 hlib, .ptr dw.stBid 0, flush, .ptr sb soff, sb, soff, dw, nI, nO, aI, aO,
      rfl, rfl, rfl, hf0, hf5, ⟨sb, soff, sblk, rfl, hsb2.trans hsblk, hsperm, hsin, hsal⟩, hinv7,
      ?_, ?_, ?_, ?_, (hrf "pending_out" (by decide)).trans hpo, (hn "pending" (by decide)).trans hpend,
      hsb, hfresh, hm0sb, hsberr, (hzs _).trans r_ni, (hzsN _).trans r_ai, (hzs _).trans r_no,
      (hzsN _).trans r_ao, haO, hwr2, hdisj, ?_⟩,
    .ptr dw.stBid 0, flush, lvl, rfl, (hi "level" (by decide)).trans hlvl, hlvl0⟩, dw.stBid, flush, rfl, hx, hM22⟩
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
      exact Or.inr ⟨⟨ib, ioff, iblk, rfl, (hunch ib hib_n.1.1).trans hib, hiin, hiby⟩, hdI, hne⟩

end Zlib.Proof

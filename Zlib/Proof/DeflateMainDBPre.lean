import Zlib.Proof.DeflateMainDBCall

/-!
# `deflate()` — the block functions' preconditions at the dispatch (`Zlib.Proof.DeflateMainDBPre`)

`dmDBBlockPre_of`: the frozen `DeflateBlockPre` at the dispatch entry, when `avail_out ≠ 0`. The case
`avail_out = 0` (correction C6) and `match_available = 0` for `deflate_fast` / `deflate_rle` / `deflate_huff`
(correction C8) stay named hypotheses.
-/

namespace Zlib.Proof

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate

set_option maxRecDepth 200000
set_option maxHeartbeats 1600000

theorem dmDBBlockPre_of {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (_h : InitLibzAllProps prog gEnv m0 os0)
    {m mc m3 : Mem} {os : OSState} {sb : BlockId} {soff : Int64} {flush : BitVec IntKind.i32.bits} {st : BlockId}
    {lf : Int} {dw : DeflateWitness} {mm : Mem}
    (E : DMDBEnv prog gEnv m0 os0 m mc m3 os sb soff flush st lf dw mm)
    (hao' : readNatField? prog.tags mm (.ptr sb soff) "z_stream_s" "avail_out" ≠ some 0) :
    DeflateBlockPre prog gEnv m0 os0 mm os [.ptr st 0, .int .i32 flush] := by
  obtain ⟨hpre, hx, f1, f2, hmu, hlibc, hst, hno, hao, hlf, hmut, hrd, hdw, hinv, hinv3, hd, _⟩ := E
  subst hdw
  obtain ⟨⟨hC, _, hinvm, hxm, hlfm, _, _, _⟩, hstat, hpdm, _⟩ := hd
  obtain ⟨⟨_, hlibm, strm, fl, r, hargsC, hretC, hor⟩, strm1, mr, mb, hhd, heff, _, _⟩ := hC
  injection hargsC with eS eT; subst eS
  injection eT with eT _; injection eT with _ eT; subst eT
  rcases hor with ⟨hbad, _⟩ | ⟨sb2, soff2, dw2, nI3, nI', nO3, nO', aI3, aI', aO3, aO', wrap0, hd0, eptr, hinvA,
    hinvB, hacc, _, _, _, _, hni3, hai3, hno3, hao3, hni', hai', hno', hao'', hle1, hle2, h19, h20, h21, h22, _, _,
    _, _, _, _, hfp, _, _, hsl⟩
  · cases hbad
  injection eptr with e1 e2; subst e1 e2
  have e := deflateStateInv_unique_de hinvA hinv3; subst e
  clear hinvB
  obtain ⟨hlib, sp, fl', hargs, hstx⟩ := hpre
  injection hargs with e1 _
  rcases hstx with hbad | ⟨sb', soff', dw0, nI, nO, aI, aO, owned, hdd, hpt, htc, hinv0, ⟨ti, hti⟩, ⟨to_, hto⟩,
    ⟨dt, hdt⟩, _, _, _, _, hsbo, hfr, hm0, hsbe, hni, hai, hno0, hao0, hrdi, hwro, hpb⟩
  · subst hbad; cases e1
  subst hpt; injection e1 with e1 e2; subst e1 e2
  have hdw0 := deflateStateInv_unique_de hinv0 hinv; subst dw0
  have hstO : dw2.stBid ∈ dw2.ownedList := by simp [DeflateWitness.ownedList]
  have hsbne : sb ≠ dw2.stBid := fun e => hsbo (by rw [e]; exact hstO)
  have hob : ∀ x, x ≠ dw2.stBid → m3.blocks x = m.blocks x := fun x hxn => (hmut.2.1 x hxn).trans (hmu.2 x)
  have hS3 := hob sb hsbne
  -- unify the `m3` reads with the `m` reads
  have eN : nO3 = nO := by
    rw [readField?_congr_block _ hS3, hno0] at hno3; exact (Option.some.inj hno3).symm
  have eA : aO3 = aO := by
    rw [readNatField?_congr_block _ hS3, hao0] at hao3; exact (Option.some.inj hao3).symm
  have eNI : nI3 = nI := by
    rw [readField?_congr_block _ hS3, hni] at hni3; exact (Option.some.inj hni3).symm
  have eAI : aI3 = aI := by
    rw [readNatField?_congr_block _ hS3, hai] at hai3; exact (Option.some.inj hai3).symm
  subst eN eA eNI eAI
  have hAOm : aO' ≠ 0 := fun h0 => hao' (by rw [hao'', h0])
  have hAO : aO3 ≠ 0 := by omega
  -- the frame `m3 → mm`
  have hkeep : ∀ x, (m3.blocks x).isSome = true → x ≠ sb → x ∉ dw2.ownedList →
      ¬ (aO' < aO3 ∧ PtrBlock nO3 = some x) → mm.blocks x = m3.blocks x := by
    intro x hs h1 h2 h3
    refine hfp.1 x hs ?_
    rintro (e | e | e)
    · exact h1 e
    · exact h2 e
    · exact h3 e
  -- writable output at `mm`
  obtain ⟨hwr3, hdj⟩ : Writable m3 nO3 aO3 ∧ DisjointFrom nO3 (fun b => b ∈ dw2.ownedList ∨ b = sb) := by
    rcases hwro with h0 | ⟨⟨b, o, blk, rfl, hb, hp, hin⟩, hdj⟩
    · exact absurd h0 hAO
    · have hbne : b ≠ dw2.stBid := fun e => hdj b rfl (Or.inl (by rw [e]; exact hstO))
      exact ⟨⟨b, o, blk, rfl, (hob b hbne).trans hb, hp, hin⟩, hdj⟩
  have hwrm : Writable mm nO' aO' ∧ DisjointFrom nO' (fun b => b ∈ dw2.ownedList ∨ b = sb) ∧
      PtrBlock nO' = PtrBlock nO3 := by
    by_cases hlt : aO' < aO3
    · obtain ⟨ob, ooff, hnOb, hnO', _, _, hw⟩ := h22 hlt
      rcases hw with h0 | hw
      · exact absurd h0 hAOm
      · have hpb' : PtrBlock nO' = PtrBlock nO3 := by rw [hnO', hnOb]; rfl
        exact ⟨hw, fun b hb => hdj b (hpb' ▸ hb), hpb'⟩
    · have eA' : aO' = aO3 := by omega
      have eN' := h21 eA'
      subst eN'; subst eA'
      obtain ⟨b, o, blk, hp, hb, hpm, hin⟩ := hwr3
      subst hp
      refine ⟨⟨b, o, blk, rfl, ?_, hpm, hin⟩, hdj, rfl⟩
      rw [hkeep b (by simp [hb]) (fun e => hdj b rfl (Or.inr e)) (fun hm => hdj b rfl (Or.inl hm))
        (fun ⟨hl, _⟩ => Nat.lt_irrefl _ hl)]
      exact hb
  -- readable input at `mm`
  have hrdm : aI' = 0 ∨ (Readable mm nI' aI' ∧ DisjointFrom nI' (fun b => b ∈ dw2.ownedList ∨ b = sb) ∧
      PtrBlock nI' ≠ PtrBlock nO') := by
    by_cases hz : aI' = 0
    · exact Or.inl hz
    right
    have hAI : aI3 ≠ 0 := by omega
    rcases hrdi with h0 | ⟨hrd3, hdjI⟩
    · exact absurd h0 hAI
    have hne3 : PtrBlock nI3 ≠ PtrBlock nO3 := by
      rcases hpb.1 with h0 | h0 | h0
      · exact absurd h0 hAI
      · exact absurd h0 hAO
      · exact h0
    by_cases hlt : aI' < aI3
    · obtain ⟨ib, ioff, hnIb, hnI', hr⟩ := h20 hlt
      have hpbI : PtrBlock nI' = PtrBlock nI3 := by rw [hnI', hnIb]; rfl
      rcases hr with h0 | hr
      · exact absurd h0 hz
      · exact ⟨hr, fun b hb => hdjI b (hpbI ▸ hb), by rw [hpbI, hwrm.2.2]; exact hne3⟩
    · have eA' : aI' = aI3 := by omega
      have eN' := h19 eA'
      subst eN'; subst eA'
      refine ⟨?_, hdjI, by rw [hwrm.2.2]; exact hne3⟩
      obtain ⟨b, o, blk, hp, hb, hin, hbytes⟩ := hrd3
      subst hp
      have hbne : b ≠ dw2.stBid := fun e => hdjI b rfl (Or.inl (by rw [e]; exact hstO))
      refine ⟨b, o, blk, rfl, ?_, hin, hbytes⟩
      rw [hkeep b (by rw [hob b hbne, hb]; rfl) (fun e => hdjI b rfl (Or.inr e)) (fun hm => hdjI b rfl (Or.inl hm))
        (fun ⟨_, e⟩ => hne3 (by rw [e]; rfl)), hob b hbne]
      exact hb
  have tc3 : TypedCell prog.tags m3 (.ptr sb soff) (.structTy "z_stream_s") := by
    rcases htc with ⟨b, o, blk, hp, hb, h1, h2, h3⟩; cases hp; exact ⟨_, _, blk, rfl, hS3.trans hb, h1, h2, h3⟩
  have tcm := dm_tc_le heff tc3
  obtain ⟨ad, had⟩ := hinv3.1.2.2.2.2.2.2.1
  obtain ⟨⟨ti', hti'⟩, ⟨to', hto'⟩, _, ⟨dt', hdt'⟩⟩ := hacc ⟨⟨ti, (readNatField?_congr_block _ hS3).trans hti⟩,
    ⟨to_, (readNatField?_congr_block _ hS3).trans hto⟩, ⟨ad, had⟩, ⟨dt, (readIntField?_congr_block _ hS3).trans hdt⟩⟩
  have hstm : ∃ status, readIntField? prog.tags mm (.ptr dw2.stBid 0) "internal_state" "status" = some status ∧
      113 ≤ status := by
    rcases hstat with h1 | h1
    · exact ⟨113, h1, by decide⟩
    · exact ⟨666, h1, by decide⟩
  exact ⟨hlibm, .ptr dw2.stBid 0, flush, .ptr sb soff, sb, soff, dw2, nI', nO', aI', aO', rfl, rfl, rfl, f1, f2,
    tcm, hinvm, hstm, ⟨ti', hti'⟩, ⟨to', hto'⟩, Or.inr ⟨dt', hdt'⟩, hxm.pendOut _ _ _ dw2 rfl hinvm hpdm, hpdm,
    hsbo, hfr, hm0, hsbe, hni', hai', hno', hao'', by omega, hwrm.1, hwrm.2.1, hrdm, hsl,
    ⟨flush.toInt, hlfm, by omega⟩⟩

/-- Named hypothesis (correction C6): the block functions' frozen precondition also when the dispatch is entered
with `avail_out = 0` (the header exactly filled the output). False for the current frozen `DeflateBlockPre`. -/
def DMDBGapC6 (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) : Prop :=
  ∀ m mc m3 os sb soff flush st lf dw mm,
    DMDBEnv prog gEnv m0 os0 m mc m3 os sb soff flush st lf dw mm →
    readNatField? prog.tags mm (.ptr sb soff) "z_stream_s" "avail_out" = some 0 →
    DeflateBlockPre prog gEnv m0 os0 mm os [.ptr st 0, .int .i32 flush]

/-- Named hypothesis (correction C8, UNCHECKED): `match_available = 0` whenever the dispatch selects
`deflate_fast`, `deflate_rle` or `deflate_huff` (`match_available` is set only by `deflate_slow`, and a switch away
from `deflate_slow` goes through `deflateParams`' `deflate(strm, Z_BLOCK)`, after which it is 0). -/
def DMDBGapC8 (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) : Prop :=
  ∀ m mc m3 os sb soff flush st lf dw mm (lvl sg : Int),
    DMDBEnv prog gEnv m0 os0 m mc m3 os sb soff flush st lf dw mm →
    readIntField? prog.tags mm (.ptr st 0) "internal_state" "level" = some lvl →
    readIntField? prog.tags mm (.ptr st 0) "internal_state" "strategy" = some sg →
    lvl ≠ 0 → (sg = 2 ∨ sg = 3 ∨ (configurationTableVals[lvl.toNat]!).2.2.2.2 = "deflate_fast") →
    readIntField? prog.tags mm (.ptr st 0) "internal_state" "match_available" = some 0

theorem dmDBPre_of {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {userExt : ExtHandler}
    (h : InitLibzAllProps prog gEnv m0 os0) (B : DeflateBlockFns prog gEnv m0 os0 userExt)
    (g6 : DMDBGapC6 prog gEnv m0 os0) (g8 : DMDBGapC8 prog gEnv m0 os0) : DMDBPre B := by
  intro m mc m3 os sb soff flush st lf dw mm E lvl sg hlv hsg
  have hbp : DeflateBlockPre prog gEnv m0 os0 mm os [.ptr st 0, .int .i32 flush] := by
    by_cases h0 : readNatField? prog.tags mm (.ptr sb soff) "z_stream_s" "avail_out" = some 0
    · exact g6 m mc m3 os sb soff flush st lf dw mm E h0
    · exact dmDBBlockPre_of h E h0
  have hinvm : DeflateStateInv prog.tags gEnv mm (.ptr sb soff) dw := E.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1.2.2.1
  have hdw := E.2.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨_, _, _, lvl', _, _, _, _, _, hlv', hl0, _, _, _, _⟩ := hinvm.1.2.2.2.2.2.2.2.2.2.2.2.1
  have elv : lvl' = lvl := by rw [hdw] at hlv'; rw [hlv] at hlv'; exact (Option.some.inj hlv').symm
  subst elv
  refine ⟨fun hz => ?_, fun hz h2 => ?_, fun hz h2 h3 => ?_, fun hz h2 h3 c hc hcs => ?_⟩
  · rw [B.stored.pre_eq]; exact ⟨hbp, _, _, rfl, by rw [hlv, hz]⟩
  · rw [B.huff.pre_eq]
    exact ⟨hbp, _, _, lvl', rfl, hlv, by omega, g8 m mc m3 os sb soff flush st lf dw mm lvl' sg E hlv hsg hz (Or.inl h2)⟩
  · rw [B.rle.pre_eq]
    exact ⟨hbp, _, _, lvl', rfl, hlv, by omega,
      g8 m mc m3 os sb soff flush st lf dw mm lvl' sg E hlv hsg hz (Or.inr (Or.inl h3))⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl
    · exfalso
      rw [B.stored.sym_eq] at hcs
      have hk : 1 ≤ lvl'.toNat ∧ lvl'.toNat ≤ 9 := by omega
      have : ∀ k, k < 10 → 1 ≤ k → (configurationTableVals[k]!).2.2.2.2 ≠ "deflate_stored" := by decide
      exact this _ (by omega) hk.1 hcs.symm
    · rw [B.fast.pre_eq]
      rw [B.fast.sym_eq] at hcs
      exact ⟨hbp, _, _, lvl', rfl, hlv, by omega,
        g8 m mc m3 os sb soff flush st lf dw mm lvl' sg E hlv hsg hz (Or.inr (Or.inr hcs.symm))⟩
    · rw [B.slow.pre_eq]; exact ⟨hbp, _, _, lvl', rfl, hlv, by omega⟩

end Zlib.Proof

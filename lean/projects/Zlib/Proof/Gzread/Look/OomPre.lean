import Zlib.Proof.Gzread.Look.AfterFree

/-! # `gz_look`, allocation failure: `gz_error(state, Z_MEM_ERROR, "out of memory")` precondition
(`Zlib.Proof.GzreadLookOomPre`) -/

namespace Zlib.Proof
open C99 Machine C99.Sem C99.Proof VCGen Zlib.Spec Zlib.Gzread Zlib.Proof.GzlibCore
set_option maxRecDepth 200000

theorem gzL_oomStr_alloc {m : Mem} {bid : BlockId} (hle : m.nextBlock ≤ bid)
    {base : UInt64} (hsz : gzLookOomStr.utf8ByteSize + 1 < ptrDiffLimit) :
    let m' := allocAt m bid hle (gzLookOomStr.utf8ByteSize + 1) 1 .ro .global base
      (fun i => .byte ((gzLookOomStr.toUTF8[i]?).getD 0)) hsz (by decide) (Nat.mod_one _)
    ROExt m m' ∧ OptCString m' (.ptr bid 0) := by
  intro m'
  let blk : Block := ⟨gzLookOomStr.utf8ByteSize + 1, 1, .ro, .global, base,
    fun i => .byte ((gzLookOomStr.toUTF8[i]?).getD 0), hsz, by decide, Nat.mod_one _⟩
  have hblk : m'.blocks bid = some blk := allocAt_blocks_eq m bid hle _ _ _ _ _ _ _ _ _
  have hro : ROExt m m' := by
    refine ⟨Nat.le_trans hle (Nat.le_succ _), ?_, ?_⟩
    · intro b hb
      exact allocAt_blocks_ne _ _ _ _ _ _ _ _ _ _ _ _ (Nat.ne_of_lt (Nat.lt_of_lt_of_le hb hle))
    · intro b blk' hge hs
      by_cases heq : b = bid
      · subst b; rw [hblk] at hs; cases hs; exact ⟨rfl, rfl⟩
      · rw [allocAt_blocks_ne _ _ _ _ _ _ _ _ _ _ _ _ heq, m.fresh b hge] at hs; cases hs
  have hstr : m'.strlenAt bid 0 = some gzLookOomStr.utf8ByteSize := by
    let p := m.alloc (gzLookOomStr.utf8ByteSize + 1) 1 .ro .global base
      (fun i => .byte ((gzLookOomStr.toUTF8[i]?).getD 0)) hsz (by decide) (Nat.mod_one _)
    have hstr0 : p.2.strlenAt p.1 0 = some gzLookOomStr.utf8ByteSize :=
      strlenAt_alloc_strLit hsz rfl (by decide) (by decide)
    have hblks_eq : p.2.blocks p.1 = m'.blocks bid := by
      change p.2.blocks m.nextBlock = m'.blocks bid
      rw [alloc_blocks_eq, hblk]
    unfold Mem.strlenAt at hstr0 ⊢
    rw [← hblks_eq]
    exact hstr0
  exact ⟨hro, Or.inr ⟨bid, 0, _, rfl, hstr⟩⟩

theorem gzL_libGlobalsOk_roExt {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m m' : Mem} {os : OSState}
    (hlib : LibGlobalsOk prog gEnv m0 os0 m os) (hro : ROExt m m') :
    LibGlobalsOk prog gEnv m0 os0 m' os := by
  rcases hlib with ⟨hall, hnon, hbase⟩
  obtain ⟨eblk, heblk, hszE, halE, hpermE, hkindE⟩ := hbase.errnoValid
  refine ⟨hall, hnon, ?_, hbase.errnoBlkEq, ?_, fun _ hf => False.elim hf, fun _ _ hf => False.elim hf, fun _ _ hf => nomatch hf⟩
  · intro b hm0b hne0
    have heq := hbase.roGlobals b hm0b hne0
    rcases Option.isSome_iff_exists.mp hm0b with ⟨blk0, hblk0⟩
    have hmb : m.blocks b = some blk0 := heq.trans hblk0
    exact (hro.2.1 b (lt_nextBlock_of_some hmb)).trans heq
  · exact ⟨eblk, (hro.2.1 os.errnoBlk (lt_nextBlock_of_some heblk)).trans heblk,
      hszE, halE, hpermE, hkindE⟩

/-- `GzErrorCorePre` with a `NULL` message transfers to a fresh string literal message. -/
theorem gzErrorCorePre_after_strLit {prog : Prog} {gEnv : Env} {m0 m m' : Mem} {os0 os : OSState}
    {st : Val} {ev : BitVec 32} {sb : BlockId}
    (hpre : GzErrorCorePre prog gEnv m0 os0 m os [st, .int .i32 ev, .null])
    (hro : ROExt m m') (hsb : m.blocks sb = none) (hcs : OptCString m' (.ptr sb 0)) :
    GzErrorCorePre prog gEnv m0 os0 m' os [st, .int .i32 ev, .ptr sb 0] := by
  have hkeep : ∀ {b blk}, m.blocks b = some blk → m'.blocks b = m.blocks b :=
    fun hb => hro.2.1 _ (lt_nextBlock_of_some hb)
  have hlib' := gzL_libGlobalsOk_roExt hpre.1 hro
  rcases hpre with ⟨hlib, st0, ev0, ma0, gzBid, pathBid, msgBid?, hargs, hst, ⟨gblk, hgb, hgk, hgp, hgs, hga⟩,
    hfr, hpf, ⟨pblk, hpb, hpk, hpp, plen, hpl⟩, ⟨curErr, hce, hmsg⟩, hne1, hne2, _, _⟩
  cases hargs
  have hg' := hkeep hgb
  have hp' := hkeep hpb
  refine ⟨hlib', st, ev, .ptr sb 0, gzBid, pathBid, msgBid?, rfl, hst, ⟨gblk, hg'.trans hgb, hgk, hgp, hgs, hga⟩, hfr,
    by subst hst; rwa [readField?_congr_block prog.tags hg'], ⟨pblk, hp'.trans hpb, hpk, hpp, plen,
      by rwa [strlenAt_of_blocks_eq hp']⟩, ⟨curErr, by subst hst; rwa [readIntField?_congr_block prog.tags hg'], ?_⟩,
    hne1, hne2, hcs, fun b hb hbad => ?_⟩
  · subst hst
    cases msgBid? with
    | none =>
      dsimp only at hmsg ⊢
      rw [readField?_congr_block prog.tags hg']; exact hmsg
    | some mb =>
      dsimp only at hmsg ⊢
      obtain ⟨h1, h2, mblk, hmb, hmk, hmp, ml, hml⟩ := hmsg
      have hm' := hkeep hmb
      exact ⟨h1, by rwa [readField?_congr_block prog.tags hg'], mblk, hm'.trans hmb, hmk, hmp, ml,
        by rwa [strlenAt_of_blocks_eq hm']⟩
  · simp only [PtrBlock] at hb; cases hb
    rcases hbad with rfl | rfl | hmb | rfl
    · rw [hgb] at hsb; cases hsb
    · rw [hpb] at hsb; cases hsb
    · cases msgBid? with
      | none => cases hmb
      | some mb =>
        cases hmb; obtain ⟨_, _, mblk, hmb', _⟩ := hmsg; rw [hmb'] at hsb; cases hsb
    · obtain ⟨eblk, he, _⟩ := hlib.2.2.errnoValid; rw [he] at hsb; cases hsb

/-- The `gz_error` call precondition on the allocation-failure path. -/
theorem gzLook_oomPre {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m2 : Mem} {os2 : OSState} {gw : GzWitness} (hstep : GzReadStepPre prog gEnv m0 os0 m2 os2 gw)
    (hsz : gzLookOomStr.utf8ByteSize + 1 < ptrDiffLimit) (sb : BlockId) (hle : m2.nextBlock ≤ sb) (base : UInt64) :
    GzErrorCorePre prog gEnv m0 os0 (allocAt m2 sb hle (gzLookOomStr.utf8ByteSize + 1) 1 .ro .global base
        (fun i => .byte ((gzLookOomStr.toUTF8[i]?).getD 0)) hsz (by decide) (Nat.mod_one _)) os2
      [.ptr gw.gzBid 0, .int .i32 (BitVec.ofInt 32 (-4)), .ptr sb 0] := by
  obtain ⟨hro, hcs⟩ := gzL_oomStr_alloc (base := base) hle hsz
  exact gzErrorCorePre_after_strLit (gzErrorCorePre_of_inv _ hstep.1 hstep.2.1 hstep.2.2.2.1) hro
    (m2.fresh sb hle) hcs

end Zlib.Proof

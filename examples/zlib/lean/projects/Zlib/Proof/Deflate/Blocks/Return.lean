import Zlib.Proof.Deflate.Blocks.LazyEnv
import Zlib.Proof.Deflate.Blocks.FlushStep

/-!
# Block-function returns as identity posts (`Zlib.Proof.DeflateBlocksReturn`)

`deflateBlockPost_refl`: at a `return r` point whose state satisfies the `r`-specific clauses of
`dbA1_BlockPostO`, the frozen block post holds from that state to itself. Composed with the loop-head
`BlockPostComposes` and the `DeflateBlockStep`s of the path (`fill_step_and_pre2`, `emit_step_and_pre2`,
`flushBlock_step`, via `deflateBlockPost_of_step`), this yields the frozen post of every exit of
`deflate_huff` / `deflate_rle`, e.g. `FLUSH_BLOCK`'s `return need_more` (`avail_out = 0`) and
`finish_started`.
-/

namespace Zlib.Proof

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate

theorem deflateBlockPost_refl {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m : Mem} {os : OSState} {sb : BlockId} {soff : Int64} {dw : DeflateWitness}
    {flush : BitVec IntKind.i32.bits} {r : BitVec IntKind.u32.bits}
    {nI nO : Val} {aI aO look mav pend : Nat}
    (hlib : LibGlobalsOk prog gEnv m0 os0 m os)
    (hinv : DeflateStateInv prog.tags gEnv m (.ptr sb soff) dw)
    (r_ni : readField? prog.tags m (.ptr sb soff) "z_stream_s" "next_in" = some nI)
    (r_ai : readNatField? prog.tags m (.ptr sb soff) "z_stream_s" "avail_in" = some aI)
    (r_no : readField? prog.tags m (.ptr sb soff) "z_stream_s" "next_out" = some nO)
    (r_ao : readNatField? prog.tags m (.ptr sb soff) "z_stream_s" "avail_out" = some aO)
    (r_lk : readNatField? prog.tags m (.ptr dw.stBid 0) "internal_state" "lookahead" = some look)
    (r_mav : readNatField? prog.tags m (.ptr dw.stBid 0) "internal_state" "match_available" = some mav)
    (r_pd : readNatField? prog.tags m (.ptr dw.stBid 0) "internal_state" "pending" = some pend)
    (hr : r.toInt = 0 ∨ r.toInt = 1 ∨ r.toInt = 2 ∨ r.toInt = 3)
    (hr13 : r.toInt = 1 ∨ r.toInt = 3 →
      pend = 0 ∧
      readField? prog.tags m (.ptr dw.stBid 0) "internal_state" "pending_out" = some (.ptr dw.pbufBid 0) ∧
      readNatField? prog.tags m (.ptr dw.stBid 0) "internal_state" "sym_next" = some 0 ∧
      (readIntField? prog.tags m (.ptr dw.stBid 0) "internal_state" "level" = some 0 →
        readIntField? prog.tags m (.ptr dw.stBid 0) "internal_state" "block_start" =
          (readNatField? prog.tags m (.ptr dw.stBid 0) "internal_state" "strstart").map Nat.cast) ∧
      aI = 0 ∧ look = 0 ∧ mav = 0)
    (hr1 : r.toInt = 1 → flush.toInt ≠ 0) (hr2 : r.toInt = 2 → aO = 0)
    (hr23 : r.toInt = 2 ∨ r.toInt = 3 → flush.toInt = 4)
    (hr0 : r.toInt = 0 → aO = 0 ∨ (aI = 0 ∧ flush.toInt = 0))
    (hslk : dbN1_RestSlackO prog.tags m dw) :
    dbN1_FrozenBlockPostOld prog gEnv m0 os0 m os [.ptr dw.stBid 0, .int .i32 flush] (.int .u32 r) m os := by
  refine ⟨⟨rfl, hlib, .ptr dw.stBid 0, flush, .ptr sb soff, sb, soff, dw, nI, nI, nO, nO, aI, aI, aO, aO,
    look, mav, pend, r, rfl, rfl, rfl, rfl, hr, hinv, hinv, id, rfl, r_ni, r_ai, r_no, r_ao,
    r_ni, r_ai, r_no, r_ao, r_lk, r_mav, r_pd, Nat.le_refl _, Nat.le_refl _, fun _ => rfl,
    fun h => absurd h (Nat.lt_irrefl _), fun _ => rfl, fun h => absurd h (Nat.lt_irrefl _),
    hr13, hr1, hr2, hr23, hr0, fun _ _ => ?_, fun _ _ => rfl, PreservesOutsideRange.refl _ _ _ _,
    ⟨fun _ _ _ => rfl, fun b blk h0 h1 _ => by rw [h0] at h1; cases h1⟩,
    StackPostPreserved.refl _ _, fun b blk hb _ => Or.inl (by simp [hb]), hslk⟩,
    dw, sb, soff, nO, aO, aO, [], fun _ => False, rfl, hinv.1.2.2.2.2.2.2.2.1, r_no, r_ao, r_ao,
    LocalEffect.refl m os, fun b hb => hb.elim (fun ht => absurd ht (touchesBlock_nil b)) False.elim⟩
  dsimp only
  exact ⟨Or.inr ⟨rfl, Nat.le_refl _⟩, fun _ => ⟨Or.inl rfl, fun h => absurd h (Nat.lt_irrefl _)⟩,
    fun _ h => (hr13 h).2.2.2.2.1⟩

/-- `deflate_huff` with the already-proved `flush_pending` spec plugged in; remaining parameters are the
unfinished callees (`fill_window` against `FillWindowPost2`, `_tr_flush_block`) and the body VC. -/
noncomputable def deflateHuffSpec_fp {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (ffw : FillWindowSpec2 prog gEnv m0 os0 userExt) (ftfb : TrFlushBlockSpecF prog gEnv m0 os0 userExt)
    (hvc : DeflateHuffVC prog gEnv m0 os0 userExt ffw ftfb (dbL_fp h userExt) (longestMatchSpec2 h userExt)) :
    FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) deflateTU_fn_deflate_huff
      (DeflateFastPre2 prog gEnv m0 os0) (dbA1_FrozenBlockPostO prog gEnv m0 os0) :=
  deflateHuffSpec h userExt ffw ftfb (dbL_fp h userExt) (longestMatchSpec2 h userExt) hvc

/-- `deflate_rle` with the proved `flush_pending` spec plugged in. -/
noncomputable def deflateRleSpec_fp {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (ffw : FillWindowSpec2 prog gEnv m0 os0 userExt) (ftfb : TrFlushBlockSpecF prog gEnv m0 os0 userExt)
    (scanInv : SymState → Nat → SymState → Prop) (scanMeas : SymState → Nat)
    (hvc : DeflateRleVC prog gEnv m0 os0 userExt ffw ftfb (dbL_fp h userExt) (longestMatchSpec2 h userExt) scanInv scanMeas) :
    FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) deflateTU_fn_deflate_rle
      (DeflateFastPre2 prog gEnv m0 os0) (dbA1_FrozenBlockPostO prog gEnv m0 os0) :=
  deflateRleSpec h userExt ffw ftfb (dbL_fp h userExt) (longestMatchSpec2 h userExt) scanInv scanMeas hvc

end Zlib.Proof

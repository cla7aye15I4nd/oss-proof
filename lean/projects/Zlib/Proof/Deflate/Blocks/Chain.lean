import Zlib.Proof.Deflate.Blocks.Fill

/-!
# Hash-chain invariant under `strstart += k`, and loop-invariant glue (`Zlib.Proof.DeflateBlocksChain`)

Every emitting step of a block function advances `strstart` (by `1` for a literal, by `match_length`
for a match) without touching `head` / `prev`. `validPrevChain_add` shows `ValidPrevChain` survives
when every `head` entry is `0` or below the old bound (the strict `DeflateStrictHeadExtra` form), and
`BlockPostComposes` is reflexive and extends along `DeflateBlockStep`.
-/

namespace Zlib.Proof

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate

theorem PrevReachable.le_bound_blk {tags : TypeEnv} {m : Mem} {hB pB : BlockId} {hsize wsize bound p : Nat}
    (h : PrevReachable tags m hB pB hsize wsize bound p) : p ≤ bound := by
  cases h with
  | head _ _ hle _ _ => exact hle
  | step _ _ hle _ _ => exact hle

theorem prevReachable_of_add {tags : TypeEnv} {m : Mem} {hB pB : BlockId} {hsize wsize bound k p : Nat}
    (hv : ValidPrevChain tags m hB pB hsize wsize bound)
    (hstrict : ∀ i < hsize, ∀ hv : BitVec 16,
      Sem.readVal tags m hB (Int64.ofNat (2 * i)) (.int .u16) = some (.int .u16 hv) →
      hv.toNat = 0 ∨ hv.toNat < bound)
    (h : PrevReachable tags m hB pB hsize wsize (bound + k) p) :
    PrevReachable tags m hB pB hsize wsize bound p := by
  induction h with
  | head hi hp0 _ hhor hrv =>
    rcases hstrict _ hi _ hrv with h0 | hlt
    · omega
    · exact .head hi hp0 (by omega) (by omega) hrv
  | step _ hp0 _ hhor hrv ih =>
    obtain ⟨pv', hrv', hlt⟩ := hv.2 _ ih
    rw [hrv] at hrv'
    simp only [Option.some.injEq] at hrv'
    have hpv := eq_of_heq (Val.int.inj hrv').2
    subst hpv
    have := ih.le_bound_blk
    exact .step ih hp0 (by omega) (by omega) hrv

/-- `ValidPrevChain` with bound `strstart` gives it with bound `strstart + k` under strict heads. -/
theorem validPrevChain_add {tags : TypeEnv} {m : Mem} {hB pB : BlockId} {hsize wsize bound : Nat}
    (k : Nat) (hv : ValidPrevChain tags m hB pB hsize wsize bound)
    (hstrict : ∀ i < hsize, ∀ hv : BitVec 16,
      Sem.readVal tags m hB (Int64.ofNat (2 * i)) (.int .u16) = some (.int .u16 hv) →
      hv.toNat = 0 ∨ hv.toNat < bound) :
    ValidPrevChain tags m hB pB hsize wsize (bound + k) := by
  refine ⟨fun i hi => ?_, fun p hp => hv.2 p (prevReachable_of_add hv hstrict hp)⟩
  obtain ⟨x, hx, hle⟩ := hv.1 i hi
  exact ⟨x, hx, by omega⟩

/-! ## Loop-invariant glue -/

theorem blockPostComposes_refl {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {mE : Mem} {osE : OSState} {args : List Val} : BlockPostComposes prog gEnv m0 os0 mE osE args mE :=
  fun _ _ _ h => h

/-- Extending the loop-head composition along a non-returning step that starts in a state satisfying
the corrected block precondition. -/
theorem blockPostComposes_step {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {mE m m1 : Mem} {osE : OSState} {args : List Val}
    (hc : BlockPostComposes prog gEnv m0 os0 mE osE args m)
    (hp : DeflateFastPre2 prog gEnv m0 os0 m osE args)
    (hst : DeflateBlockStep prog gEnv m0 os0 m osE args m1) :
    BlockPostComposes prog gEnv m0 os0 mE osE args m1 :=
  fun _ _ _ h => hc _ _ _ (deflateBlockPost_of_step hp.1 hst h)

end Zlib.Proof

import Zlib.Proof.Gzwrite.Zero.Top

/-! # `gz_zero` termination with `μ = skip` (`Zlib.Proof.GzwriteZeroTerm`)

With the iteration relation `GzZeroSkipDec` ("`state->skip` strictly decreases and stays `≥ 0`"),
`GzZeroTermHyp` is proved outright.  `GzZeroSkipDec` itself is what one iteration must establish; it needs
`n ≥ 1` after `n -= strm->avail_in`, i.e. `avail_in = 0` after a successful `gz_comp(state, Z_NO_FLUSH)`
(`GzCompPostZ`, which in compressed mode rests on `GzwDeflateNoFlushDrains`). -/

namespace Zlib.Proof
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzwrite Zlib.Proof.GzlibCore

def GzZeroSkipDec (tags : TypeEnv) (gz : BlockId) (m : Mem) (_os : OSState) (m' : Mem) (_os' : OSState)
    (_sk : BitVec 64) : Prop :=
  ∃ s s' : Int, readIntField? tags m (.ptr gz 0) "gz_state" "skip" = some s ∧
    readIntField? tags m' (.ptr gz 0) "gz_state" "skip" = some s' ∧ (_sk ≠ 0 → 0 ≤ s' ∧ s' < s)

def gzZeroSkipMeas (tags : TypeEnv) (gz : BlockId) (m : Mem) : Nat :=
  ((readIntField? tags m (.ptr gz 0) "gz_state" "skip").getD 0).toNat

theorem gzZeroTermHyp_skip (tags : TypeEnv) (LI : BlockId → Mem → OSState → Mem → OSState → BitVec 32 → Prop) :
    GzZeroTermHyp LI (GzZeroSkipDec tags) := by
  refine ⟨fun gz m _ => gzZeroSkipMeas tags gz m, fun gz mm osm m os _ m' os' sk _ hif hsk => ?_⟩
  obtain ⟨s, s', h1, h2, hd⟩ := hif
  obtain ⟨h0, hlt⟩ := hd hsk
  show gzZeroSkipMeas tags gz m' < gzZeroSkipMeas tags gz m
  unfold gzZeroSkipMeas; rw [h1, h2]; simp only [Option.getD_some]; omega

end Zlib.Proof

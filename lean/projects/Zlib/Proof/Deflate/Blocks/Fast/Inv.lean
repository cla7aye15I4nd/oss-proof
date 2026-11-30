import Zlib.Proof.Deflate.Blocks.Fast.Head
import Zlib.Proof.Deflate.Blocks.Scratch

/-!
# `deflate_fast`: the fast-specific loop invariant (M8 / M9) (`Zlib.Proof.DeflateBlocksFastInv`)

What is true about `head` between iterations: every non-zero entry `hv` was inserted while
`MIN_MATCH` bytes of lookahead were available, so `hv + 3 ≤ strstart + lookahead`. Within one
iteration `T := strstart + lookahead` is constant (emission moves bytes from `lookahead` to
`strstart`), so the arms are handled by the `T`-indexed form `FastHeadBelow`:
* `fastHeadBelow_insert`: an `INSERT_STRING` at position `p` with `p + 3 ≤ T` keeps it
  (the literal arm inserts at `strstart` under `lookahead ≥ 3`; the match arm's
  `max_insert_length` loop inserts at `strstart + j` for `j < match_length` under
  `lookahead - match_length ≥ 3`);
* `fastHeadBound_iff_below`: `FastHeadBound` is `FastHeadBelow` at `T = strstart + lookahead`;
* `fastHeadBelow_advance`: moving `k` bytes from `lookahead` to `strstart` (head untouched) keeps it.
`fastLoopInvS` is `blockLoopInvS fastScratch` strengthened with `FastHeadBound`. At loop entry it
follows from `DeflateFastPre2` when `lookahead ≥ 3` (`fastLoopInv_entry_of_look3`); for
`lookahead < 3` it does not (M9), nor is it carried by the frozen `fill_window` post (M9).

## M9 resolved as M11 (missing invariant clause)

From the shared invariant: `DeflateStrictHeadExtra` gives `hv = 0 ∨ hv + insert < strstart`, and
`DeflateBaseRestExtra` gives `3 ≤ lookahead → insert = 0`. For `lookahead ≥ 3` this yields the bound
(`fastHead_of_inv`). For `lookahead < 3` it yields `hv + 3 ≤ strstart + lookahead` only when
`insert + lookahead ≥ 2`, and nothing forces that: the state `lookahead = 0`, `insert = 0`,
`head[h] = strstart - 1 ≠ 0` (level ≠ 0) satisfies every clause of `DeflateStateInv`, `DeflateFastPre2`
and `DeflateBlockLoopExtra`. From it `deflate_fast` runs `fill_window` (no input, `lookahead + insert < 3`,
so no insert and no change to `head`), breaks on `lookahead == 0`, sets `insert = min(strstart, 2) = 2`
and must then return `DeflateStateInv`, whose `DeflateStrictHeadExtra` now demands
`head[h] + 2 < strstart` — false. The strong `fill_window` post (`FillWindowPostStrong`, via
`FwHashState`) only re-exposes `hv + ins < strstart`, so it cannot help either.

The state is unreachable: every hashed position `p` (by `INSERT_STRING` in `deflate_fast` /
`deflate_slow` under `lookahead ≥ MIN_MATCH`, their insert loops up to `strstart + lookahead - 3`,
`fill_window`'s loop under `lookahead + insert ≥ MIN_MATCH` at `p = strstart - insert`, and
`deflateSetDictionary` up to `strstart + lookahead - 3`) satisfies `p + 3 ≤ strstart + lookahead`
when inserted; `strstart + lookahead` never decreases except by a slide, which subtracts `w_size` from
`strstart` and from (or zeroes) every entry. **M11**: add to the `level ≠ 0 ∨ matches = 0` branch of
`DeflateStrictHeadExtra` the clause
`∀ i < hash_size, head[i] = 0 ∨ head[i] + MIN_MATCH ≤ strstart + lookahead`
(`M11HeadClause` below), and correspondingly to the `fill_window` strong post (its insert loop and
slide preserve it; `FwHashState` would carry it with `strstart + lookahead` as horizon). With it,
`FastHeadBound` is immediate (`fastHeadBound_of_M11`) and `fastLoopInvS` collapses into `blockLoopInvS`.
-/

namespace Zlib.Proof

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate

/-- Every non-zero `head` entry is at least `MIN_MATCH` below the horizon `T`. -/
def FastHeadBelow (tags : TypeEnv) (m : Mem) (dw : DeflateWitness) (T : Nat) : Prop :=
  ∀ hsize, readNatField? tags m (.ptr dw.stBid 0) "internal_state" "hash_size" = some hsize →
    ∀ i < hsize, ∃ hv : BitVec 16,
      Sem.readVal tags m dw.headBid (Int64.ofNat (2 * i)) (.int .u16) = some (.int .u16 hv) ∧
      (hv.toNat = 0 ∨ hv.toNat + 3 ≤ T)

theorem fastHeadBound_iff_below {tags : TypeEnv} {m : Mem} {dw : DeflateWitness} {ss look : Nat}
    (hss : readNatField? tags m (.ptr dw.stBid 0) "internal_state" "strstart" = some ss)
    (hlk : readNatField? tags m (.ptr dw.stBid 0) "internal_state" "lookahead" = some look) :
    FastHeadBound tags m dw ↔ FastHeadBelow tags m dw (ss + look) := by
  constructor
  · intro hb hsize hhs i hi; exact hb ss look hsize hss hlk hhs i hi
  · intro hb ss' look' hsize hss' hlk' hhs i hi
    have e1 : ss' = ss := Option.some.inj (hss'.symm.trans hss)
    have e2 : look' = look := Option.some.inj (hlk'.symm.trans hlk)
    subst e1 e2
    exact hb hsize hhs i hi

/-- `INSERT_STRING` at position `p` (`head[h] = p`, other entries unchanged) with `p + 3 ≤ T`. -/
theorem fastHeadBelow_insert {tags : TypeEnv} {m m' : Mem} {dw : DeflateWitness} {T p h : Nat}
    (hb : FastHeadBelow tags m dw T) (hp : p + 3 ≤ T) (hp16 : p < 65536)
    (hhs : ∀ hsize, readNatField? tags m' (.ptr dw.stBid 0) "internal_state" "hash_size" = some hsize →
      readNatField? tags m (.ptr dw.stBid 0) "internal_state" "hash_size" = some hsize)
    (hnew : Sem.readVal tags m' dw.headBid (Int64.ofNat (2 * h)) (.int .u16) =
      some (.int .u16 (BitVec.ofNat 16 p)))
    (hoth : ∀ i, i ≠ h → Sem.readVal tags m' dw.headBid (Int64.ofNat (2 * i)) (.int .u16) =
      Sem.readVal tags m dw.headBid (Int64.ofNat (2 * i)) (.int .u16)) :
    FastHeadBelow tags m' dw T := by
  intro hsize hhs' i hi
  by_cases hih : i = h
  · subst hih
    refine ⟨BitVec.ofNat 16 p, hnew, Or.inr ?_⟩
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hp16]; exact hp
  · obtain ⟨hv, hrd, hc⟩ := hb hsize (hhs hsize hhs') i hi
    exact ⟨hv, (hoth i hih).trans hrd, hc⟩

/-- Raising the horizon (or keeping it) with `head` untouched. -/
theorem fastHeadBelow_mono {tags : TypeEnv} {m m' : Mem} {dw : DeflateWitness} {T T' : Nat}
    (hb : FastHeadBelow tags m dw T) (hT : T ≤ T')
    (hhd : m'.blocks dw.headBid = m.blocks dw.headBid)
    (hhs : ∀ hsize, readNatField? tags m' (.ptr dw.stBid 0) "internal_state" "hash_size" = some hsize →
      readNatField? tags m (.ptr dw.stBid 0) "internal_state" "hash_size" = some hsize) :
    FastHeadBelow tags m' dw T' := by
  intro hsize hhs' i hi
  obtain ⟨hv, hrd, hc⟩ := hb hsize (hhs hsize hhs') i hi
  refine ⟨hv, by rw [readVal_eq_of_blocks_eq tags hhd]; exact hrd, ?_⟩
  omega

/-- Emission step: `k` bytes move from `lookahead` to `strstart`; `head` untouched. -/
theorem fastHeadBound_advance {tags : TypeEnv} {m m' : Mem} {dw : DeflateWitness} {ss look k : Nat}
    (hb : FastHeadBelow tags m dw (ss + look)) (hk : k ≤ look)
    (hss' : readNatField? tags m' (.ptr dw.stBid 0) "internal_state" "strstart" = some (ss + k))
    (hlk' : readNatField? tags m' (.ptr dw.stBid 0) "internal_state" "lookahead" = some (look - k))
    (hhd : m'.blocks dw.headBid = m.blocks dw.headBid)
    (hhs : ∀ hsize, readNatField? tags m' (.ptr dw.stBid 0) "internal_state" "hash_size" = some hsize →
      readNatField? tags m (.ptr dw.stBid 0) "internal_state" "hash_size" = some hsize) :
    FastHeadBound tags m' dw :=
  (fastHeadBound_iff_below hss' hlk').mpr (fastHeadBelow_mono hb (by omega) hhd hhs)

/-- The strengthened `deflate_fast` loop invariant. -/
def FastHeadInv (prog : Prog) (gEnv : Env) (m : Mem) (stBid : BlockId) : Prop :=
  ∀ sb soff dw, dw.stBid = stBid → DeflateStateInv prog.tags gEnv m (.ptr sb soff) dw → FastHeadBound prog.tags m dw

def fastLoopInvS (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) :
    SymState → Nat → SymState → Prop := fun s0 k s1 =>
  blockLoopInvS fastScratch prog gEnv m0 os0 s0 k s1 ∧
  ∀ stBid, s0.regs.lookup "s" = some (.ptr stBid 0, huffSPtrTy) → FastHeadInv prog gEnv s1.mem stBid

/-- Entry: `DeflateFastPre2` gives the head bound when at least `MIN_MATCH` bytes are buffered. -/
theorem fastHeadInv_of_pre2 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {m : Mem} {os : OSState}
    {stBid : BlockId} {flush : BitVec IntKind.i32.bits}
    (hp : DeflateFastPre2 prog gEnv m0 os0 m os [.ptr stBid 0, .int .i32 flush])
    (h3 : ∀ look, readNatField? prog.tags m (.ptr stBid 0) "internal_state" "lookahead" = some look → 3 ≤ look) :
    FastHeadInv prog gEnv m stBid := by
  intro sb soff dw hst hinv
  rcases hp with ⟨⟨_, sP2, fl2, lvl, hargs2, hlvl, hlvl0, _⟩, _⟩
  obtain ⟨rfl, -⟩ := List.cons.inj hargs2
  rcases hinv.1.2.2.2.2.2.2.2.2.2.2.2.2.1 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      _, _, _, _, _, _, lkS, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, q7, _⟩
  rw [← hst] at h3
  exact fastHead_of_inv hinv (by rw [hst]; exact hlvl) (by omega) q7 (h3 _ q7)

/-- M11: the missing horizon clause on `head` (stated over the memory of a deflate state). -/
def M11HeadClause (tags : TypeEnv) (m : Mem) (dw : DeflateWitness) : Prop :=
  ∀ ss look hsize,
    readNatField? tags m (.ptr dw.stBid 0) "internal_state" "strstart" = some ss →
    readNatField? tags m (.ptr dw.stBid 0) "internal_state" "lookahead" = some look →
    readNatField? tags m (.ptr dw.stBid 0) "internal_state" "hash_size" = some hsize →
    ∀ i < hsize, ∃ hv : BitVec 16,
      Sem.readVal tags m dw.headBid (Int64.ofNat (2 * i)) (.int .u16) = some (.int .u16 hv) ∧
      (hv.toNat = 0 ∨ hv.toNat + 3 ≤ ss + look)

theorem fastHeadBound_of_M11 {tags : TypeEnv} {m : Mem} {dw : DeflateWitness}
    (h : M11HeadClause tags m dw) : FastHeadBound tags m dw := h

end Zlib.Proof

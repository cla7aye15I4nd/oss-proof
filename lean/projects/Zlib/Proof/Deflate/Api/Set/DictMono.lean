import Zlib.Proof.Deflate.Fill.Window

/-!
# Raising the bound of the hash-chain invariants (`Zlib.Proof.DeflateApiSetDictMono`)

`deflateSetDictionary` inserts the positions `strstart … strstart + lookahead - 3` above `strstart`. To use
`fill_window`'s insert-step lemmas (`fwHashState_insert_step`, which insert below a fixed bound `S` with
`str + ins = S`) with `S = strstart + lookahead - 2`, the loop-entry chain invariants at `strstart` are raised
to `S`: every chain reachable under the larger bound is reachable under the smaller one.
-/

namespace Zlib.Proof.DeflateApi

open C99 Machine C99.Sem C99.Proof Zlib.Spec Zlib.Proof

theorem dapiM_prevReach_down {tags : TypeEnv} {m : Mem} {hb pb : BlockId} {hsize wsize ss S p : Nat}
    (hle : ss ≤ S) (hv : ValidPrevChain tags m hb pb hsize wsize ss)
    (hr : PrevReachable tags m hb pb hsize wsize S p) :
    PrevReachable tags m hb pb hsize wsize ss p ∧ p ≤ ss := by
  induction hr with
  | @head i h0 hi hpos h1 h2 hrv =>
    obtain ⟨h0', hrv', hb'⟩ := hv.1 i hi
    have e : h0' = h0 := eq_of_heq (Val.int.inj (Option.some.inj (hrv'.symm.trans hrv))).2
    subst e
    exact ⟨PrevReachable.head hi hpos hb' (by omega) hrv, hb'⟩
  | @step q pv hq hpos h1 h2 hrv ih =>
    obtain ⟨ihr, ihle⟩ := ih
    obtain ⟨pv', hrv', hlt'⟩ := hv.2 q ihr
    have e : pv' = pv := eq_of_heq (Val.int.inj (Option.some.inj (hrv'.symm.trans hrv))).2
    subst e
    exact ⟨PrevReachable.step ihr hpos (by omega) (by omega) hrv, by omega⟩

theorem dapiM_validPrevChain_up {tags : TypeEnv} {m : Mem} {hb pb : BlockId} {hsize wsize ss S : Nat}
    (hle : ss ≤ S) (hv : ValidPrevChain tags m hb pb hsize wsize ss) :
    ValidPrevChain tags m hb pb hsize wsize S :=
  ⟨fun i hi => let ⟨h0, r, b⟩ := hv.1 i hi; ⟨h0, r, by omega⟩,
   fun p hp => hv.2 p (dapiM_prevReach_down hle hv hp).1⟩

theorem dapiM_slidReach_down {tags : TypeEnv} {m : Mem} {hb pb : BlockId} {hsize wsize ss S p : Nat}
    (hle : ss ≤ S) (hv : SlidOnceValid tags m hb pb hsize wsize ss 0)
    (hr : SlidPrevReachable tags m hb pb hsize wsize S p) :
    SlidPrevReachable tags m hb pb hsize wsize ss p ∧ p < ss := by
  induction hr with
  | @head i h0 hi hpos h1 h2 hrv =>
    obtain ⟨h0', hrv', hb'⟩ := hv.1 i hi
    have e : h0' = h0 := eq_of_heq (Val.int.inj (Option.some.inj (hrv'.symm.trans hrv))).2
    subst e
    have hlt : h0'.toNat - wsize < ss := by omega
    exact ⟨SlidPrevReachable.head hi hpos (by omega) (by omega) hrv, hlt⟩
  | @step q pv hq hpos h1 h2 hrv ih =>
    obtain ⟨ihr, ihlt⟩ := ih
    obtain ⟨pv', hrv', hlt'⟩ := hv.2 q ihr
    have e : pv' = pv := eq_of_heq (Val.int.inj (Option.some.inj (hrv'.symm.trans hrv))).2
    subst e
    have hw : wsize ≤ pv'.toNat := by omega
    simp only [hw, ↓reduceIte] at hlt'
    exact ⟨SlidPrevReachable.step ihr hpos (by omega) (by omega) hrv, by omega⟩

theorem dapiM_slidOnce_up {tags : TypeEnv} {m : Mem} {hb pb : BlockId} {hsize wsize ss ins : Nat}
    (hv : SlidOnceValid tags m hb pb hsize wsize ss 0) :
    SlidOnceValid tags m hb pb hsize wsize (ss + ins) ins :=
  ⟨fun i hi => let ⟨h0, r, b⟩ := hv.1 i hi; ⟨h0, r, by omega⟩,
   fun p hp => hv.2 p (dapiM_slidReach_down (Nat.le_add_right ss ins) hv hp).1⟩

end Zlib.Proof.DeflateApi

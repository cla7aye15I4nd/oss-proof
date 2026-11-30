import Zlib.Proof.Deflate.Blocks.Spec

/-!
# `deflate_fast`: the `head`-entry bound needed by its tail (`Zlib.Proof.DeflateBlocksFastHead`)

The tail sets `insert = min(strstart, MIN_MATCH - 1)`, and `DeflateStrictHeadExtra` then requires
`hv + insert < strstart` for every non-zero `head` entry. Between iterations of the fast loop the true
fact is `FastHeadBound`: every inserted position `p` had `MIN_MATCH` bytes of lookahead when inserted,
and `strstart + lookahead` only grows (emission moves bytes from `lookahead` to `strstart`, `fill_window`
adds input; a slide shifts both sides by `w_size`), so `hv = 0 ∨ hv + 3 ≤ strstart + lookahead`.
At the break (`lookahead = 0`) this gives the tail's `hv + min(strstart, 2) < strstart`
(`fastHead_tail`). It follows from `DeflateStateInv` when `lookahead ≥ 3` (`fastHead_of_inv`), but
neither `DeflateFastPre2` (for `lookahead < 3`) nor the frozen `fill_window` post carries it (M9).
-/

namespace Zlib.Proof

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate

def FastHeadBound (tags : TypeEnv) (m : Mem) (dw : DeflateWitness) : Prop :=
  ∀ ss look hsize,
    readNatField? tags m (.ptr dw.stBid 0) "internal_state" "strstart" = some ss →
    readNatField? tags m (.ptr dw.stBid 0) "internal_state" "lookahead" = some look →
    readNatField? tags m (.ptr dw.stBid 0) "internal_state" "hash_size" = some hsize →
    ∀ i < hsize, ∃ hv : BitVec 16,
      Sem.readVal tags m dw.headBid (Int64.ofNat (2 * i)) (.int .u16) = some (.int .u16 hv) ∧
      (hv.toNat = 0 ∨ hv.toNat + 3 ≤ ss + look)

/-- At the loop exit (`lookahead = 0`) the bound gives the tail's strict-head clause for
`insert = min(strstart, 2)`. -/
theorem fastHead_tail {tags : TypeEnv} {m : Mem} {dw : DeflateWitness} {ss hsize : Nat}
    (hb : FastHeadBound tags m dw)
    (hss : readNatField? tags m (.ptr dw.stBid 0) "internal_state" "strstart" = some ss)
    (hlk : readNatField? tags m (.ptr dw.stBid 0) "internal_state" "lookahead" = some 0)
    (hhs : readNatField? tags m (.ptr dw.stBid 0) "internal_state" "hash_size" = some hsize) :
    ∀ i < hsize, ∃ hv : BitVec 16,
      Sem.readVal tags m dw.headBid (Int64.ofNat (2 * i)) (.int .u16) = some (.int .u16 hv) ∧
      (hv.toNat = 0 ∨ hv.toNat + min ss 2 < ss) := by
  intro i hi
  obtain ⟨hv, hrd, hc⟩ := hb ss 0 hsize hss hlk hhs i hi
  refine ⟨hv, hrd, ?_⟩
  rcases hc with h0 | h3
  · exact Or.inl h0
  · right; omega

/-- With `lookahead ≥ 3` (so `insert = 0`) and `level ≠ 0`, the state invariant gives the bound. -/
theorem fastHead_of_inv {tags : TypeEnv} {gEnv : Env} {m : Mem} {strmPtr : Val} {dw : DeflateWitness}
    {lvl : Int} {look : Nat}
    (hinv : DeflateStateInv tags gEnv m strmPtr dw)
    (hlvl : readIntField? tags m (.ptr dw.stBid 0) "internal_state" "level" = some lvl) (hlvl0 : lvl ≠ 0)
    (hlk : readNatField? tags m (.ptr dw.stBid 0) "internal_state" "lookahead" = some look) (h3 : 3 ≤ look) :
    FastHeadBound tags m dw := by
  intro ss look' hsize hss hlk' hhs i hi
  have el : look' = look := Option.some.inj (hlk'.symm.trans hlk)
  subst look'
  rcases hinv with ⟨hcore, ⟨_, _, hmatch⟩, hstrict, _⟩
  rcases hcore.2.2.2.2.2.2.2.2.2.2.2.2.1 with ⟨wbits, wsize, wmask, winSize, w1, w2, w3, w4, w5, w6, w7, w8,
    w9, w10, w11, w12, w13, w14, w15, _hh,
    bsS, mlS, pmS, maS, ssS, msS, lkS, plS, mcS, mlzS, gmS, nmS, insS, slS, hwS, wblk,
    q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15,
    e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, wb, wbytes⟩
  rcases hcore.2.2.2.2.2.2.2.2.2.2.2.1 with ⟨gzidx, method, lastFlush, level, strategy, rg, rm, eme, r3, r5, l1, l2,
    r6, l3, l4⟩
  have elv : level = lvl := Option.some.inj (r5.symm.trans hlvl)
  subst elv
  obtain ⟨matches_, rmt⟩ : ∃ mt, readNatField? tags m (.ptr dw.stBid 0) "internal_state" "matches" = some mt := by
    rcases hcore.2.2.2.2.2.2.2.2.2.2.2.2.2.1 with ⟨_, _, _, _, _, _, _, _, mt, _, _, _, _, _, _, _, _, _, _, _, _,
      _, _, rmt, _⟩
    exact ⟨mt, rmt⟩
  have hins := (hmatch mlS maS lkS level strategy lastFlush bsS ssS insS q2 q4 q7 r5 r6 r3 q1 q5 q13).2.2
  have elk : lkS = look := Option.some.inj (q7.symm.trans hlk)
  have ess : ssS = ss := Option.some.inj (q5.symm.trans hss)
  subst elk ess
  have hins0 := hins h3
  subst hins0
  obtain ⟨hh1, _⟩ := hstrict.1 level matches_ hsize wsize ssS 0 r5 rmt hhs w2 q5 q13
  obtain ⟨hv, hrd, hc⟩ := hh1 (Or.inl hlvl0) i hi
  exact ⟨hv, hrd, by omega⟩

/-- (A2) After the Phase-1 merge `FastHeadBound` is part of the invariant (`DeflateHeadHorizon`, `level ≠ 0`). -/
theorem dbA2_fhb_of_inv {tags : TypeEnv} {gEnv : Env} {m : Mem} {p : Val} {dw : DeflateWitness} {lvl : Int}
    (hinv : DeflateStateInv tags gEnv m p dw)
    (hlvl : readIntField? tags m (.ptr dw.stBid 0) "internal_state" "level" = some lvl) (hlvl0 : lvl ≠ 0) :
    FastHeadBound tags m dw := by
  intro ss look hsize h1 h2 h3 i hi
  rcases hinv.1.2.2.2.2.2.2.2.2.2.2.2.2.1 with ⟨_, wsize, _, _, _, rws, _⟩
  rcases hinv.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1 with ⟨_, _, _, _, _, _, _, _, mt, _, _, _, _,
    _, _, _, _, _, _, _, _, _, _, rmt, _⟩
  obtain ⟨hh1, _⟩ := hinv.2.2.1.2 lvl mt hsize wsize ss look hlvl rmt h3 rws h1 h2
  exact hh1 (Or.inl hlvl0) i hi

end Zlib.Proof

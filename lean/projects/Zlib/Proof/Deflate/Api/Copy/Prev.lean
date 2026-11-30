import Zlib.Proof.Deflate.Api.Copy.Copy10

/-!
# `deflateCopy`: hash-chain clauses along the partial `prev` copy (`Zlib.Proof.DeflateApiCopyPrev`)

`ValidPrevChain` / `SlidOnceValid` only constrain `prev` at positions reachable from `head`
(`PrevReachable` / `SlidPrevReachable`). Under `DeflateStrictHeadExtra` (resp. the head clause of
`SlidOnceValid`) every reachable position `p` satisfies `0 < p ∧ p + insert < strstart`, so a copy that
agrees with the source on `head` and on the `prev` indices `p % w_size` of such positions satisfies the
same clause. `hcov` is the coverage condition the copy count `slid || strstart - insert > w_size ?
w_size : strstart - insert` provides.
-/

namespace Zlib.Proof.DeflateApi

open C99 Machine C99.Sem C99.Proof Zlib.Spec Zlib.Proof

theorem prevReachable_transport {tags : TypeEnv} {m m' : Mem} {hB pB hB' pB' : BlockId}
    {hsize wsize S I c : Nat}
    (hhead : ∀ i < hsize, Sem.readVal tags m' hB' (Int64.ofNat (2 * i)) (.int .u16) =
      Sem.readVal tags m hB (Int64.ofNat (2 * i)) (.int .u16))
    (hprev : ∀ j < c, Sem.readVal tags m' pB' (Int64.ofNat (2 * j)) (.int .u16) =
      Sem.readVal tags m pB (Int64.ofNat (2 * j)) (.int .u16))
    (hcov : ∀ p, 0 < p → p + I < S → p % wsize < c)
    (hstrict : ∀ i < hsize, ∃ hv : BitVec 16,
      Sem.readVal tags m hB (Int64.ofNat (2 * i)) (.int .u16) = some (.int .u16 hv) ∧
      (hv.toNat = 0 ∨ hv.toNat + I < S))
    (hvc : ValidPrevChain tags m hB pB hsize wsize S) {p : Nat}
    (hr : PrevReachable tags m' hB' pB' hsize wsize S p) :
    PrevReachable tags m hB pB hsize wsize S p ∧ 0 < p ∧ p + I < S := by
  induction hr with
  | @head i hv hi h0 hle hlt hrd =>
    rw [hhead i hi] at hrd
    obtain ⟨hv', hrd', hs⟩ := hstrict i hi
    rw [hrd'] at hrd; injection hrd with e; injection e with e1 e2; subst e2
    refine ⟨.head hi h0 hle hlt hrd', h0, ?_⟩
    rcases hs with hz | hs
    · omega
    · exact hs
  | @step q pv _ h0 hle hlt hrd ih =>
    obtain ⟨hq, hq0, hqs⟩ := ih
    rw [hprev _ (hcov q hq0 hqs)] at hrd
    obtain ⟨pv', hrd', hlt'⟩ := hvc.2 q hq
    rw [hrd'] at hrd; injection hrd with e; injection e with e1 e2; subst e2
    exact ⟨.step hq h0 hle hlt hrd', h0, by omega⟩

/-- `ValidPrevChain` transports to a copy that agrees on `head` and on the covered `prev` indices. -/
theorem validPrevChain_transport {tags : TypeEnv} {m m' : Mem} {hB pB hB' pB' : BlockId}
    {hsize wsize S I c : Nat}
    (hhead : ∀ i < hsize, Sem.readVal tags m' hB' (Int64.ofNat (2 * i)) (.int .u16) =
      Sem.readVal tags m hB (Int64.ofNat (2 * i)) (.int .u16))
    (hprev : ∀ j < c, Sem.readVal tags m' pB' (Int64.ofNat (2 * j)) (.int .u16) =
      Sem.readVal tags m pB (Int64.ofNat (2 * j)) (.int .u16))
    (hcov : ∀ p, 0 < p → p + I < S → p % wsize < c)
    (hstrict : ∀ i < hsize, ∃ hv : BitVec 16,
      Sem.readVal tags m hB (Int64.ofNat (2 * i)) (.int .u16) = some (.int .u16 hv) ∧
      (hv.toNat = 0 ∨ hv.toNat + I < S))
    (hvc : ValidPrevChain tags m hB pB hsize wsize S) :
    ValidPrevChain tags m' hB' pB' hsize wsize S := by
  refine ⟨fun i hi => ?_, fun p hp => ?_⟩
  · obtain ⟨hv, hrd, hle⟩ := hvc.1 i hi
    exact ⟨hv, (hhead i hi).trans hrd, hle⟩
  · obtain ⟨hpm, hp0, hps⟩ := prevReachable_transport hhead hprev hcov hstrict hvc hp
    obtain ⟨pv, hrd, hlt⟩ := hvc.2 p hpm
    exact ⟨pv, (hprev _ (hcov p hp0 hps)).trans hrd, hlt⟩

theorem slidPrevReachable_transport {tags : TypeEnv} {m m' : Mem} {hB pB hB' pB' : BlockId}
    {hsize wsize S I c : Nat}
    (hhead : ∀ i < hsize, Sem.readVal tags m' hB' (Int64.ofNat (2 * i)) (.int .u16) =
      Sem.readVal tags m hB (Int64.ofNat (2 * i)) (.int .u16))
    (hprev : ∀ j < c, Sem.readVal tags m' pB' (Int64.ofNat (2 * j)) (.int .u16) =
      Sem.readVal tags m pB (Int64.ofNat (2 * j)) (.int .u16))
    (hcov : ∀ p, 0 < p → p + I < S → p % wsize < c)
    (hso : SlidOnceValid tags m hB pB hsize wsize S I) {p : Nat}
    (hr : SlidPrevReachable tags m' hB' pB' hsize wsize S p) :
    SlidPrevReachable tags m hB pB hsize wsize S p ∧ 0 < p ∧ p + I < S := by
  induction hr with
  | @head i hv hi h0 hle hlt hrd =>
    rw [hhead i hi] at hrd
    obtain ⟨hv', hrd', hs⟩ := hso.1 i hi
    rw [hrd'] at hrd; injection hrd with e; injection e with e1 e2; subst e2
    refine ⟨.head hi h0 hle hlt hrd', by omega, ?_⟩
    rcases hs with hz | hs
    · omega
    · exact hs
  | @step q pv _ h0 hle hlt hrd ih =>
    obtain ⟨hq, hq0, hqs⟩ := ih
    rw [hprev _ (hcov q hq0 hqs)] at hrd
    obtain ⟨pv', hrd', hlt'⟩ := hso.2 q hq
    rw [hrd'] at hrd; injection hrd with e; injection e with e1 e2; subst e2
    exact ⟨.step hq h0 hle hlt hrd', by omega, by split at hlt' <;> omega⟩

/-- `SlidOnceValid` transports to a copy that agrees on `head` and on the covered `prev` indices. -/
theorem slidOnceValid_transport {tags : TypeEnv} {m m' : Mem} {hB pB hB' pB' : BlockId}
    {hsize wsize S I c : Nat}
    (hhead : ∀ i < hsize, Sem.readVal tags m' hB' (Int64.ofNat (2 * i)) (.int .u16) =
      Sem.readVal tags m hB (Int64.ofNat (2 * i)) (.int .u16))
    (hprev : ∀ j < c, Sem.readVal tags m' pB' (Int64.ofNat (2 * j)) (.int .u16) =
      Sem.readVal tags m pB (Int64.ofNat (2 * j)) (.int .u16))
    (hcov : ∀ p, 0 < p → p + I < S → p % wsize < c)
    (hso : SlidOnceValid tags m hB pB hsize wsize S I) :
    SlidOnceValid tags m' hB' pB' hsize wsize S I := by
  refine ⟨fun i hi => ?_, fun p hp => ?_⟩
  · obtain ⟨hv, hrd, hle⟩ := hso.1 i hi
    exact ⟨hv, (hhead i hi).trans hrd, hle⟩
  · obtain ⟨hpm, hp0, hps⟩ := slidPrevReachable_transport hhead hprev hcov hso hp
    obtain ⟨pv, hrd, hlt⟩ := hso.2 p hpm
    exact ⟨pv, (hprev _ (hcov p hp0 hps)).trans hrd, hlt⟩

/-- Coverage provided by the copy count `slid || strstart - insert > w_size ? w_size : strstart - insert`
(unsigned subtraction; `insert ≤ strstart` from the invariant). -/
theorem dcPrev_cover {wsize S I c : Nat} (hw : 0 < wsize) (hIS : I ≤ S)
    (hc : c = wsize ∨ (S - I ≤ wsize ∧ c = S - I)) :
    ∀ p, 0 < p → p + I < S → p % wsize < c := by
  intro p _ hp
  rcases hc with rfl | ⟨hle, rfl⟩
  · exact Nat.mod_lt _ hw
  · rw [Nat.mod_eq_of_lt (by omega)]; omega

end Zlib.Proof.DeflateApi

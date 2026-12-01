import Libpsl.External.Strings
import C99.Proof.CString

/-! Proofs derived from the fixed strings boundary relations. -/

namespace Libpsl.External.Strings

open C99 Machine C99.Spec

theorem model_contracts : StringsContracts model := by
  constructor <;> intro args m os out <;> rfl

theorem strchr_progress {ext : ExtHandler} (hc : StringsContracts ext)
    {args : List Val} {m : Mem} {os : OSState} (hpre : strchrPre args m) :
    ∃ ret m' os', ext "strchr" args m os (.ok ret m' os') ∧
      StringOutcome "strchr" args m os (.ok ret m' os') := by
  rcases hpre with ⟨b, off, c, bytes, ret, rfl, hs, hr⟩
  have hstep : StringStep "strchr" [.ptr b off, .int .i32 c] m os ret m os :=
    .strchr b off c bytes m os ret hs hr
  exact ⟨ret, m, os, (hc.strchr _ _ _ _).mpr hstep, hstep⟩

theorem strcmp_progress {ext : ExtHandler} (hc : StringsContracts ext)
    {args : List Val} {m : Mem} {os : OSState} (hpre : strcmpPre args m) :
    ∃ ret m' os', ext "strcmp" args m os (.ok ret m' os') ∧
      StringOutcome "strcmp" args m os (.ok ret m' os') := by
  rcases hpre with ⟨b1, b2, o1, o2, a, b, rfl, h1, h2⟩
  let ret : Val := .int .i32 ((strcmpBytes a b).toBitVec)
  have hstep : StringStep "strcmp" [.ptr b1 o1, .ptr b2 o2] m os ret m os :=
    .strcmp b1 b2 o1 o2 a b m os _ h1 h2 rfl
  exact ⟨ret, m, os, (hc.strcmp _ _ _ _).mpr hstep, hstep⟩

theorem strncmp_progress {ext : ExtHandler} (hc : StringsContracts ext)
    {args : List Val} {m : Mem} {os : OSState} (hpre : strncmpPre args m) :
    ∃ ret m' os', ext "strncmp" args m os (.ok ret m' os') ∧
      StringOutcome "strncmp" args m os (.ok ret m' os') := by
  rcases hpre with ⟨a, b, oa, ob, n, expected, rfl, read⟩
  have step := StringStep.strncmp a b oa ob n expected expected m os read rfl
  exact ⟨_, m, os, (hc.strncmp _ _ _ _).mpr step, step⟩

private theorem comparisonByte_some {m : Mem} {b : BlockId} {off : Int64} {n i : Nat}
    (read : Readable m (.ptr b off) n) (hi : i < n) :
    ∃ v, comparisonByte m b off i = some v := by
  rcases read with ⟨_, _, blk, eq, hblk, bounds, bytes⟩
  cases eq
  obtain ⟨v, byte⟩ := bytes i hi
  have small : Mem.inBounds blk off (i + 1) = true := by
    have h := C99.Proof.inBounds_iff.mp bounds
    apply C99.Proof.inBounds_iff.mpr
    exact ⟨h.1, by omega⟩
  simp at byte
  exact ⟨v, by simp [comparisonByte, hblk, small, byte]⟩

/-- Bounded arrays suffice even when neither contains a terminator. -/
theorem strncmpPre_of_readable {m : Mem} {b1 b2 : BlockId} {o1 o2 : Int64} (n : BitVec 64)
    (left : Readable m (.ptr b1 o1) n.toNat) (right : Readable m (.ptr b2 o2) n.toNat) :
    strncmpPre [.ptr b1 o1, .ptr b2 o2, .int .u64 n] m := by
  have result (k i : Nat) (bound : i + k ≤ n.toNat) :
      ∃ r, strncmpAt m b1 b2 o1 o2 i k = some r := by
    induction k generalizing i with
    | zero => exact ⟨0, rfl⟩
    | succ k ih =>
      have hi : i < n.toNat := by omega
      obtain ⟨x, hx⟩ := comparisonByte_some left hi
      obtain ⟨y, hy⟩ := comparisonByte_some right hi
      obtain ⟨r, hr⟩ := ih (i + 1) (by omega)
      simp only [strncmpAt, hx, hy, hr]
      change ∃ z, (if x < y then some (-1 : Int32) else if y < x then some 1
        else if x == 0 then some 0 else some r) = some z
      split <;> first | exact ⟨_, rfl⟩ | skip
      split <;> first | exact ⟨_, rfl⟩ | skip
      split <;> exact ⟨_, rfl⟩
  obtain ⟨r, hr⟩ := result n.toNat 0 (by omega)
  exact ⟨b1, b2, o1, o2, n, r, rfl, hr⟩

theorem strcpy_progress {ext : ExtHandler} (hc : StringsContracts ext)
    {args : List Val} {m : Mem} {os : OSState} (hpre : strcpyPre args m) :
    ∃ ret m' os', ext "strcpy" args m os (.ok ret m' os') ∧
      StringOutcome "strcpy" args m os (.ok ret m' os') := by
  rcases hpre with ⟨bd, bs, od, so, bytes, m', rfl, hs, hw, hdis, hwrite, hframe⟩
  have hstep : StrcpyStep [.ptr bd od, .ptr bs so] m os (.ptr bd od) m' os :=
    .copy bd bs od so bytes m m' os hs hw hdis hwrite hframe
  exact ⟨.ptr bd od, m', os, (hc.strcpy _ _ _ _).mpr (by simpa [StringOutcome] using hstep),
    by simpa [StringOutcome] using hstep⟩

theorem strstr_progress {ext : ExtHandler} (hc : StringsContracts ext)
    {args : List Val} {m : Mem} {os : OSState} (hpre : strstrPre args m) :
    ∃ ret m' os', ext "strstr" args m os (.ok ret m' os') ∧
      StringOutcome "strstr" args m os (.ok ret m' os') := by
  rcases hpre with ⟨bh, bn, oh, on_, hay, needle, rfl, hh, hn⟩
  let ret := strstrResult bh oh hay needle
  have hstep : StringStep "strstr" [.ptr bh oh, .ptr bn on_] m os ret m os :=
    .strstr bh bn oh on_ hay needle m os hh hn
  exact ⟨ret, m, os, (hc.strstr _ _ _ _).mpr hstep, hstep⟩

theorem atoi_progress {ext : ExtHandler} (hc : StringsContracts ext)
    {args : List Val} {m : Mem} {os : OSState} (hpre : atoiPre args m os) :
    ∃ ret m' os', ext "atoi" args m os (.ok ret m' os') ∧
      StringOutcome "atoi" args m os (.ok ret m' os') := by
  rcases hpre with ⟨b, off, bytes, rfl, hs, herrno⟩
  by_cases ho : strtolOverflow bytes = true
  · obtain ⟨m', herr, hframe⟩ := herrno ho
    have hstep : StringStep "atoi" [.ptr b off] m os
        (.int .i32 (BitVec.ofInt 32 (strtol10Value bytes))) m' os :=
      .atoi_range b off bytes m m' os hs ho herr hframe
    exact ⟨_, m', os, (hc.atoi _ _ _ _).mpr hstep, hstep⟩
  · cases hval : strtolOverflow bytes with
    | false =>
      have hno : strtolOverflow bytes = false := hval
      have hstep : StringStep "atoi" [.ptr b off] m os
          (.int .i32 (BitVec.ofInt 32 (strtol10Value bytes))) m os :=
        .atoi b off bytes m os hs hno
      exact ⟨_, m, os, (hc.atoi _ _ _ _).mpr hstep, hstep⟩
    | true => contradiction

/-- Recover the byte sequence used by libc from the source contract’s string scan. -/
theorem cStringBytes_of_strlenAt {m : Mem} {b : BlockId} {off : Int64} {n : Nat}
    (scan : m.strlenAt b off = some n) :
    ∃ bytes : List UInt8, bytes.length = n ∧ (∀ c ∈ bytes, c ≠ 0) ∧
      CStringBytes m b off = some bytes := by
  obtain ⟨bytes, rfl, nz, read⟩ := C99.Proof.strlenAt_bytes scan
  have decode (xs : List UInt8) : Libc.allConcreteBytes (xs.map MemByte.byte) = some xs := by
    induction xs with
    | nil => rfl
    | cons v vs ih => simp [Libc.allConcreteBytes, ih]
  refine ⟨bytes, rfl, nz, ?_⟩
  unfold CStringBytes
  rw [scan]
  dsimp only [bind, Option.bind]
  rw [read]
  dsimp only [bind, Option.bind]
  rw [decode]
  simp [guard]

theorem cStringData_of_cString {m : Mem} {p : Val} (valid : CString m p) :
    ∃ bytes, CStringData m p bytes ∧ ∀ c ∈ bytes, c ≠ 0 := by
  obtain ⟨b, off, n, rfl, scan⟩ := valid
  obtain ⟨bytes, _, nz, decoded⟩ := cStringBytes_of_strlenAt scan
  exact ⟨bytes, ⟨b, off, rfl, decoded⟩, nz⟩

end Libpsl.External.Strings

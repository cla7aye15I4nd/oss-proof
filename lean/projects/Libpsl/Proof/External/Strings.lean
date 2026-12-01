import Libpsl.External.Strings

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
  let ret : Val := .int .i32 (BitVec.ofInt 32 (strcmpBytes a b).toInt)
  have hstep : StringStep "strcmp" [.ptr b1 o1, .ptr b2 o2] m os ret m os :=
    .strcmp b1 b2 o1 o2 a b m os h1 h2
  exact ⟨ret, m, os, (hc.strcmp _ _ _ _).mpr hstep, hstep⟩

theorem strncmp_progress {ext : ExtHandler} (hc : StringsContracts ext)
    {args : List Val} {m : Mem} {os : OSState} (hpre : strncmpPre args m) :
    ∃ ret m' os', ext "strncmp" args m os (.ok ret m' os') ∧
      StringOutcome "strncmp" args m os (.ok ret m' os') := by
  rcases hpre with ⟨b1, b2, o1, o2, n, a, b, rfl, h1, h2⟩
  let ret : Val := .int .i32 (BitVec.ofInt 32 (strncmpBytes a b n.toNat).toInt)
  have hstep : StringStep "strncmp" [.ptr b1 o1, .ptr b2 o2, .int .u64 n] m os ret m os :=
    .strncmp b1 b2 o1 o2 n a b m os h1 h2
  exact ⟨ret, m, os, (hc.strncmp _ _ _ _).mpr hstep, hstep⟩

theorem strcpy_progress {ext : ExtHandler} (hc : StringsContracts ext)
    {args : List Val} {m : Mem} {os : OSState} (hpre : strcpyPre args m) :
    ∃ ret m' os', ext "strcpy" args m os (.ok ret m' os') ∧
      StringOutcome "strcpy" args m os (.ok ret m' os') := by
  rcases hpre with ⟨bd, bs, od, so, bytes, m', rfl, hs, hw, hdis, hwrite, hframe⟩
  have hstep : StringStep "strcpy" [.ptr bd od, .ptr bs so] m os (.ptr bd od) m' os :=
    .strcpy bd bs od so bytes m m' os hs hw hdis hwrite hframe
  exact ⟨.ptr bd od, m', os, (hc.strcpy _ _ _ _).mpr hstep, hstep⟩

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

theorem noUB {ext : ExtHandler} (hc : StringsContracts ext) (name : String)
    (args : List Val) (m : Mem) (os : OSState)
    (hname : name = "strchr" ∨ name = "strcmp" ∨ name = "strcpy" ∨
      name = "strstr" ∨ name = "strncmp" ∨ name = "atoi") :
    ¬ ext name args m os .ub := by
  rcases hname with h | h | h | h | h | h <;> subst name
  · intro hu
    exact (hc.strchr args m os .ub).mp hu
  · intro hu
    exact (hc.strcmp args m os .ub).mp hu
  · intro hu
    exact (hc.strcpy args m os .ub).mp hu
  · intro hu
    exact (hc.strstr args m os .ub).mp hu
  · intro hu
    exact (hc.strncmp args m os .ub).mp hu
  · intro hu
    exact (hc.atoi args m os .ub).mp hu


end Libpsl.External.Strings

import Libpsl.Proof.Spec
import C99.Proof.EnumLookup

/-!
# Punycode enumeration projection

The C translation declares these as an anonymous enum.  Keep their values attached to the
translation unit's `TypeEnv` so proof-side constants agree with the body compiled from `psl.c`.
-/

namespace Libpsl.Proof.Encoding

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

open C99 C99.Sem C99.Proof Libpsl

/-- Values of the anonymous Punycode enum in the program built from the actual library TUs. -/
structure PunycodeEnumFacts (prog : Prog) : Prop where
  base : Sem.enumConst? prog.tags "base" = some 36
  tmin : Sem.enumConst? prog.tags "tmin" = some 1
  tmax : Sem.enumConst? prog.tags "tmax" = some 26
  skew : Sem.enumConst? prog.tags "skew" = some 38
  damp : Sem.enumConst? prog.tags "damp" = some 700
  initialBias : Sem.enumConst? prog.tags "initial_bias" = some 72
  initialN : Sem.enumConst? prog.tags "initial_n" = some 128
  delimiter : Sem.enumConst? prog.tags "delimiter" = some 45

/-- Kernel-checked projection for the exact translation-unit list used by libpsl. -/
theorem allFiles_punycodeEnumFacts : PunycodeEnumFacts (progOfTUs Libpsl.allFiles) := by
  constructor <;> rw [C99.Proof.enumConst_eq_fast] <;> rfl

end Libpsl.Proof.Encoding

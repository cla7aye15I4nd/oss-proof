import C99.Semantics

namespace C99.Policy

/-- Pointer arithmetic under the strict C policy. -/
def strictC17 : PointerConfig :=
  { allowAddZeroAny := false, allowNullDiffNull := false }

end C99.Policy

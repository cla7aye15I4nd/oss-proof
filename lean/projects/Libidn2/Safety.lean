import C99.ContractSafety
import Libidn2

namespace Libidn2.Spec

open C99 Machine C99.Sem C99.Spec

def strict : PointerConfig :=
  { allowAddZeroAny := false, allowNullDiffNull := false, allowUndefUIntRead := false }

/-- Every public function in `lib/free.c` is safe, terminates, satisfies its contract,
and modifies only the released block. -/
def Goal.safety : Prop :=
  StatelessSafety Libidn2.contractedFiles Libidn2.allContracts strict Libc.ExtStep

end Libidn2.Spec

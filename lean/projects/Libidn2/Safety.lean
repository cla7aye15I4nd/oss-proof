import C99.ContractSafety
import Libidn2

namespace Libidn2.Spec

open C99 Machine C99.Sem C99.Spec

def strict : PointerConfig :=
  { allowAddZeroAny := false, allowNullDiffNull := false, allowUndefUIntRead := false }

/-- Every contracted public function in `Libidn2.contractedFiles` is safe, terminates,
satisfies its contract, and modifies only its declared write set. -/
def Goal.safety : Prop :=
  StatelessSafety Libidn2.contractedFiles Libidn2.allContracts strict Libc.ExtStep

end Libidn2.Spec

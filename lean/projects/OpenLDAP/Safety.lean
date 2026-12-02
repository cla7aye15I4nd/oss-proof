import C99.ContractSafety
import OpenLDAP

namespace OpenLDAP.Spec

open C99 Machine C99.Sem C99.Spec

def strict : PointerConfig :=
  { allowAddZeroAny := false, allowNullDiffNull := false, allowUndefUIntRead := false }

/-- Every public function in `libraries/liblutil/hash.c` is safe, terminates, satisfies its
exact FNV-1 / FNV-1a hash contract, and leaves all memory outside its written target unchanged. -/
def Goal.safety : Prop :=
  StatelessSafety OpenLDAP.contractedFiles OpenLDAP.allContracts strict Libc.ExtStep

end OpenLDAP.Spec

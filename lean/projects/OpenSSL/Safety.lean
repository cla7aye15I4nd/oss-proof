import C99.ContractSafety
import OpenSSL

namespace OpenSSL.Spec

open C99 Machine C99.Sem C99.Spec

def strict : PointerConfig :=
  { allowAddZeroAny := false, allowNullDiffNull := false, allowUndefUIntRead := false }

/-- Every public function in `crypto/aes/aes_misc.c` is safe, terminates, satisfies its contract,
and leaves all caller memory unchanged. -/
def Goal.safety : Prop :=
  StatelessSafety OpenSSL.contractedFiles OpenSSL.allContracts strict Libc.ExtStep

end OpenSSL.Spec

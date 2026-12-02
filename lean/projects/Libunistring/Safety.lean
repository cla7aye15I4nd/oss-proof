import C99.ContractSafety
import Libunistring.Contracted

namespace Libunistring.Spec
open C99 Machine C99.Sem C99.Spec

def strict : PointerConfig :=
  { allowAddZeroAny := false, allowNullDiffNull := false, allowUndefUIntRead := false }

def Goal.safety : Prop :=
  StatelessSafety Libunistring.Contracted.files Libunistring.Contracted.contracts strict Libc.ExtStep

end Libunistring.Spec

import C99.ContractSafety
import Libunistring

/-!
# GNU libunistring safety statement (`Libunistring.Spec`)

Memory safety, termination, read-only frame preservation, and UTF-32 validation correctness
for `u32_check` under strict C17 pointer semantics.
-/

namespace Libunistring.Spec
open C99 Machine C99.Sem C99.Spec

def strict : PointerConfig :=
  { allowAddZeroAny := false, allowNullDiffNull := false, allowUndefUIntRead := false }

def Goal.safety : Prop :=
  StatelessSafety Libunistring.allFiles Libunistring.allContracts strict Libc.ExtStep

end Libunistring.Spec

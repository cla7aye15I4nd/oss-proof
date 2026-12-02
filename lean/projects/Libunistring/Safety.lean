import C99.ContractSafety
import Libunistring.Code.lib.unistr.«u32-check.c»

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
  StatelessSafety [Libunistring.U32Check.sourceTU] [Libunistring.U32Check.u32_check_contract] strict Libc.ExtStep

end Libunistring.Spec

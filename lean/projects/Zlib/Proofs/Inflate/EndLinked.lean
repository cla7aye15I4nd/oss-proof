import Zlib.Proofs.Zutil.Ownership
import Zlib.Proofs.Inflate.End
import Zlib.Proofs.Inflate.StateCheck

/-! Link the direct dependencies of `inflateEnd` from the two translated source files. -/

namespace Zlib.InflateSafety

open C99 C99.Sem C99.Logic C99.Proof Zlib.Code.Inflate C99.Policy

/-- Stream teardown under the modeled libc. Both the direct call to the stream checker
and the callback to the default deallocator are discharged by their source proofs. -/
theorem inflateEnd_valid {prog : Prog} {G : PMem} (hL : Linked prog)
    (hz : ZutilSafety.Linked prog) (hfree : prog.fns "free" = none) (n : Nat) :
    FnValid prog strictC17 Libc.ExtStep G n "inflateEnd" (inflateEndSpec prog.tags) := by
  apply FnValid.ofBody hL.inflateEnd ⟨rfl, rfl, rfl⟩ _ n
  intro i
  apply inflateEnd_body_of_imports hL i
  have hcheck := FnValid.ofBody hL.inflateStateCheck ⟨rfl, rfl, rfl⟩
    (inflateStateCheck_body (cfg := strictC17) (ext := Libc.ExtStep) (G := G) hL) i
  c_imports [ZutilSafety.zcfree_valid hz hfree i, hcheck]

end Zlib.InflateSafety

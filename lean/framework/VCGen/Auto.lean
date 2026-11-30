import VCGen.StructAt
import VCGen.AutoCore

/-!
# Generic VCGen Automation Facade (`VCGen.Auto`)

Re-exports `VCGen.AutoCore` (which builds without `import Lean`) together with
`C99.Proof.StructAt` and the combined `vc_step` tactic macro.
-/

namespace VCGen

/-- One automated symbolic-execution step combining `vc_unfold_to_loop` with `StructAt` access. -/
macro "vc_step" : tactic => `(tactic| (
  first
  | vc_arrow_read
  | vc_arrow_write
  | vc_member_read
  | vc_member_write
  | vc_unfold_to_loop))

end VCGen

import Libpsl.Proof.SequentialSafety
import Libpsl.Proof.ConcurrentSafety
import Libpsl.Proof.Partial
import Libpsl.Proof.Inferred

/-!
# Top-Level Safety Proof Entrypoint for `libpsl` (`Libpsl.Proof`)

Proves the complete whole-library memory-safety goal
`Libpsl.Spec.Goal.libpsl_safety := Goal.sequential_safety ∧ Goal.concurrent_read_safety`
as `Libpsl.Proof.libpsl_safety` with zero unproven hypotheses, covering:
- `Goal.lookup_safety` (`lookup_string_in_fixed_set.c` standalone DAFSA lookup safety),
- `Goal.api_safety` (all 22/22 exported `src/psl.c` public APIs across arbitrary finite `ApiAction`
  histories), and
- `Goal.concurrent_read_safety` (all 8 concurrent read-only public APIs over arbitrary finite
  `ThreadPool.Step` interleavings, reader-source preservation, per-thread postconditions, and
  post-join `psl_free` termination and postcondition safety).
-/

namespace Libpsl.Proof

/-- Whole-library memory-safety theorem for `libpsl`. -/
theorem libpsl_safety : Libpsl.Spec.Goal.libpsl_safety :=
  ⟨Libpsl.Proof.sequential_safety, Libpsl.Proof.concurrent_read_safety⟩

end Libpsl.Proof

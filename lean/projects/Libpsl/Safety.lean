import Libpsl.ConcurrentSafety
namespace Libpsl.Spec
/-- Canonical goal combines sequential APIs, lookup safety, and concurrent reader/join safety. -/
def Goal.libpsl_safety : Prop := Goal.sequential_safety ∧ Goal.concurrent_read_safety
end Libpsl.Spec

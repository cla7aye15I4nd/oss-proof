/-!
# Pure Mathematical Models for `Curl` (`Curl.Math`)

Pillar 4 (Stage 2): Pure functional models and invariants for `curl` subsystems
(`dynbuf`, `bufq`, `http1`, `urlapi`, `tool_mime`, CLI options).
Enforced by `check-arch`: NEVER imports `Core`, `Semantics`, `Logic`, or `Spec`.
-/

namespace Curl.Math

/-- Placeholder pure invariant namespace populated in Phase 4. -/
def DynBufBound (len cap limit : Nat) : Prop := len ≤ cap ∧ cap ≤ limit

end Curl.Math

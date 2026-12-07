import Lean

/-!
# Stable Curated Simp Rule Sets (`Logic.Interface.SimpSets`)

Engineering Guardrail #3: Upper proofs simplify exclusively through curated,
version-stable attribute sets rather than fragile auto-generated projection
or internal semantics lemma names.
-/

/-- Curated algebraic memory-axiom simplification rules. -/
register_simp_attr c_mem

/-- Curated weakest-precondition structural rules. -/
register_simp_attr c_wp

/-- Curated verification-condition normalization rules. -/
register_simp_attr c_vc

/-- Curated pure-mathematics domain simplification rules. -/
register_simp_attr c_math

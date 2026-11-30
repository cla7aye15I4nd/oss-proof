import Lean

/-!
# The `c_kind` simp set (`C99.Logic.KindAttr`)

Definitional equations about C's integer promotion and conversion rules on concrete
kinds. They are used with `dsimp`, so that the values the semantics computes are
rewritten into a canonical form without any proof obligation.
-/

/-- Definitional equations that evaluate integer promotions and conversions. -/
register_simp_attr c_kind

import C99.Semantics
import Lean

namespace C99.Proof

private instance : Lean.ToExpr Linkage where
  toTypeExpr := .const ``Linkage []
  toExpr l := .const (match l with
    | .export_ => ``Linkage.export_ | .hidden => ``Linkage.hidden
    | .static_ => ``Linkage.static_ | .staticInline => ``Linkage.staticInline
    | .extern_ => ``Linkage.extern_ | .externHidden => ``Linkage.externHidden
    | .dllImport => ``Linkage.dllImport) []

def quoteLinkageDecls (tus : List TU) : Lean.Expr :=
  Lean.toExpr (tus.map Sem.tuLinkageDecls)

/-- Reify the small linkage declaration table without normalizing function bodies.
The project checks its equality to the semantic table separately in the kernel. -/
macro "reflect_linkage_decls " tus:term : term =>
  `(by run_tac Lean.Elab.Tactic.liftMetaTactic fun goal => do
         goal.assign (C99.Proof.quoteLinkageDecls $tus)
         return [])

end C99.Proof

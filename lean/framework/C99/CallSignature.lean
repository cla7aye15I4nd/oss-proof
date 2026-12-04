import C99.Semantics
namespace C99.Sem
def internalPrototypeOK (prog : Prog) (sym : String) : Bool :=
  match prog.fnProtos sym, prog.fns sym with
  | some (r, ps, v), some fn => internalCallCompatible (.fnPtr r ps v) fn
  | _, _ => false

def internalCallSignatureOK (prog : Prog) (cfg : PointerConfig) (s : RunState) : Bool :=
  match stepDet prog cfg s with
  | some (.callFn sym ty ..) => (prog.fns sym).all (internalCallCompatible ty)
  | _ => true

/-- Ordinary C steps check the resolved signature before entering an internal call. -/
abbrev SignatureCheckedStep := Step
end C99.Sem

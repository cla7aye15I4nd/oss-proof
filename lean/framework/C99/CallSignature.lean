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

/-- A C step with internal call signatures checked. A mismatch has exactly one successor, UB. -/
def SignatureCheckedStep (prog : Prog) (cfg : PointerConfig) (ext : ExtHandler)
    (s t : RunState) : Prop :=
  if internalCallSignatureOK prog cfg s then Step prog cfg ext s t else t = .ub
end C99.Sem

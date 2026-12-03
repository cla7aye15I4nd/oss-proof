import C99.Proof.CallSignatureBridge
import VCGen.Gen

namespace VCGen.CallContract

open C99 C99.Sem

/-- The check for a contract is independent of the evaluated arguments and caller memory.
External symbols do not dispatch to an internal definition. -/
def signatureOK (c : CallContract) (p : Prog) : Bool :=
  (p.fns c.sym).all (fun fn => (c.paramTys.map CTy.unqual).all qualifierErasureOK &&
    internalCallCompatible (.fnPtr c.retTy c.paramTys c.variadic) fn)

/-- VCGen's call clause supplies the operand signature, the parameter equality and the
resolved symbol. One contract certificate then covers every matching dispatch frame. -/
theorem checkedStep_iff {p cfg ext s t sym ty args fs ctx env blks m os k ps}
    (c : CallContract) (cert : c.signatureOK p = true)
    (dispatch : stepDet p cfg s = some (.callFn sym ty args fs ctx env blks m os k))
    (name : c.sym = sym) (shape : ty.unqual = .fnPtr c.retTy ps c.variadic)
    (params : ps.map CTy.unqual = c.paramTys.map CTy.unqual) :
    SignatureCheckedStep p cfg ext s t ↔ Step p cfg ext s t := by
  subst sym
  cases found : p.fns c.sym with
  | none => simp [SignatureCheckedStep, internalCallSignatureOK, dispatch, found]
  | some fn =>
    simp only [signatureOK, found, Option.all, Bool.and_eq_true] at cert
    have ok := internalCallCompatible_of_callTypes shape params cert.1 cert.2
    simp [SignatureCheckedStep, internalCallSignatureOK, dispatch, found, ok]

end VCGen.CallContract

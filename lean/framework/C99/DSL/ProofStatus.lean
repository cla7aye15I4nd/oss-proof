import C99.DSL.Env
import C99.Logic.Spec
import Lean.Util.CollectAxioms

namespace C99.DSL

open Lean Elab Command Meta

/-- A checked body theorem, recorded on the particular Lean function definition. -/
structure ProofMark where
  fn : Name
  symbol : String
  contract : Name
  proofName : Name
  deriving BEq, Inhabited

private def insertMark (s : NameMap (Array ProofMark)) (mark : ProofMark) :=
  let marks := s.find? mark.fn |>.getD #[]
  if marks.contains mark then s else s.insert mark.fn (marks.push mark)

initialize proofMarks : SimplePersistentEnvExtension ProofMark (NameMap (Array ProofMark)) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := insertMark
    addImportedFn := fun modules => modules.foldl (fun s entries => entries.foldl insertMark s) {}
  }

/-- Read the ownership contract and function from a checked body theorem. A translated
copy can reuse that theorem when its complete function definition agrees. -/
def registerBodyProof (proofName : Name) (target? : Option Name := none) : CommandElabM Unit := do
  let .thmInfo thm ← getConstInfo proofName
    | throwError "expected a body theorem"
  let mark ← liftTermElabM <| forallTelescope thm.type fun binders result => do
    unless result.isAppOfArity ``C99.Logic.BodyValid 8 do
      throwError "expected a theorem concluding C99.Logic.BodyValid"
    let args := result.getAppArgs
    unless binders.contains args[4]! do
      throwError "the step index must be universally quantified"
    let some bodyName := args[6]!.constName?
      | throwError "expected a named C function definition"
    let fn := target?.getD bodyName
    let body := mkConst fn
    unless ← isDefEq args[6]! body do
      throwError "the theorem proves a different function body"
    unless ← isDefEq args[5]! (← mkAppM ``C99.FnDef.name #[body]) do
      throwError "the theorem uses a different C symbol"
    let spec := args[7]!
    let some contract := spec.getAppFn.constName?
      | throwError "expected a named ownership contract"
    let signature ← mkFreshExprMVar (← mkAppM ``C99.Logic.FnDefOK #[body, spec])
    for field in ← signature.mvarId!.constructor do field.refl
    let .lit (.strVal symbol) ← whnf args[5]!
      | throwError "expected a concrete C symbol"
    pure ({ fn, symbol, contract, proofName } : ProofMark)
  for dep in ← collectAxioms proofName do
    unless [``propext, ``Classical.choice, ``Quot.sound].contains dep do
      throwError "proof depends on unapproved axiom {dep}"
  modifyEnv fun env => proofMarks.addEntry env mark

/-- Find registered evidence for a re-emitted C definition. Distinct theorems require
an explicit choice because they may certify different contracts or assumptions. -/
def reuseBodyProof (fn : Name) (symbol : String) : CommandElabM Unit := do
  let entries := proofMarks.getState (← getEnv)
  let mut witnesses : NameSet := {}
  for (source, marks) in entries.toList do
    if marks.any (·.symbol == symbol) then
      if ← liftTermElabM <| isDefEq (mkConst fn) (mkConst source) then
        for mark in marks do witnesses := witnesses.insert mark.proofName
  match witnesses.toList with
  | [witness] => registerBodyProof witness fn
  | [] => throwError "no registered body proof for this function; use #[unproved] or supply #[proved(theoremName)]"
  | _ => throwError "multiple body proofs match this function; select one with #[proved(theoremName)]"

syntax (name := cProvedItem) (docComment)? "#[" &"proved" "]" command : command

/-- Elaborate a normal Lean theorem, preserving its documentation and modifiers. -/
def elabProvedTheorem : CommandElab := fun stx => do
  let decl := stx[4]
  unless decl.getKind == ``Parser.Command.declaration && decl[1].getKind == ``Parser.Command.«theorem» do
    throwErrorAt decl "expected a theorem after #[proved]"
  let mut mods := decl[0]
  if stx[0].getOptional?.isSome then
    if mods[0].getOptional?.isSome then throwErrorAt decl "duplicate doc comment"
    mods := mods.setArg 0 stx[0]
  elabCommand (decl.setArg 0 mods)
  let id := decl[1][1][0]
  let proofName ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
  withRef id <| registerBodyProof proofName

private def resolveFn (id : Syntax) : CommandElabM Name := do
  let fn ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
  unless (← getConstInfo fn).type.isConstOf ``C99.FnDef do
    throwErrorAt id "expected a C99.FnDef"
  return fn

/-- Members of this TU with a body theorem visible in the current imports. -/
elab "c_proved_functions% " id:ident : term => do
  let tu ← realizeGlobalConstNoOverloadWithInfo id
  let keys := (proofMarks.getState (← getEnv)).toList.map (·.1)
  let localKeys := keys.filter fun k => k.getPrefix == tu.getPrefix
  let stx ← `(term| ($id : C99.TU).items.filterMap fun
    | .fnDef body =>
      if ($(quote localKeys) : List Lean.Name).contains (C99.DSL.fnDeclName $(quote tu) body.name)
      then some body.name else none
    | _ => none)
  Elab.Term.elabTerm stx none

elab "#c_proof_status " id:ident : command => do
  let fn ← resolveFn id
  let entries := (proofMarks.getState (← getEnv)).find? fn |>.getD #[]
  if entries.isEmpty then logInfo "unproved"
  for e in entries do logInfo m!"proved for {e.contract} by {e.proofName}"

end C99.DSL

import C99.DSL.ProofStatus
import C99.DSL.Contract

namespace C99

/-- The full caller-visible DSL contract attached to the same C symbol and signature. -/
structure ClientContractFor (body : FnDef) (View : Type) where
  contract : FnContract View
  symbol : contract.fnName = body.name
  params : contract.paramTys = body.params.map (·.ty)
  variadic : contract.variadic = body.variadic
  ret : contract.retTy = body.retTy

/-- Ownership contract reviewed against one concrete C definition. -/
structure ReviewedFunction (body : FnDef) (View : Type := Unit) where
  contract : Logic.FnSpec
  signature : Logic.FnDefOK body contract
  client : Option (ClientContractFor body View) := none

def ReviewedFunction.body {fn : FnDef} {View : Type} (_ : ReviewedFunction fn View) : FnDef := fn

def ReviewedFunction.tableEntry {body : FnDef} {View : Type} (f : ReviewedFunction body View) : String × Logic.FnSpec :=
  (body.name, f.contract)

/-- An upstream translation unit exposed through a project's public Code module. -/
structure CodeUnit where
  project : String
  group : String
  codeModule : String
  source : String
  tuName : Lean.Name
  tu : TU
  reviewed : List String
  assumed : List String := []

def CodeUnit.functions (u : CodeUnit) : List String :=
  u.tu.items.filterMap fun | .fnDef f => some f.name | _ => none

open Lean Elab Command Meta

initialize reviewedEntries : SimplePersistentEnvExtension (Name × Name) (NameMap Name) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := fun s (fn, entry) => s.insert fn entry
    addImportedFn := fun modules => modules.foldl (fun s pairs =>
      pairs.foldl (fun m (fn, entry) => m.insert fn entry) s) {}
  }

/-- Register the public Code contract for this specific generated definition. -/
elab "c_reviewed_entry " body:ident " => " entry:ident : command => do
  let fn ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo body
  let decl ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo entry
  liftTermElabM <| forallTelescope (← getConstInfo decl).type fun _ result => do
    unless result.isAppOfArity ``ReviewedFunction 2 && result.getAppArgs[0]!.isConstOf fn do
      throwErrorAt entry "reviewed entry must be indexed by the named function"
  if (reviewedEntries.getState (← getEnv)).contains fn then
    throwErrorAt body "duplicate reviewed entry"
  modifyEnv fun env => reviewedEntries.addEntry env (fn, decl)

/-- Check the actual ownership contract under the theorem's binders, including its arguments. -/
private def matchesContract (entry proofName : Name) : MetaM Bool := withNewMCtxDepth do
  forallTelescope (← getConstInfo proofName).type fun _ result => do
    let (args, _, _) ← forallMetaTelescope (← getConstInfo entry).type
    let value := mkAppN (mkConst entry) args
    isDefEq (← mkAppM ``ReviewedFunction.contract #[value]) result.getAppArgs[7]!

elab "c_checked_bodies%" : term => do
  let env ← getEnv
  let reviews := reviewedEntries.getState env
  let mut keys := #[]
  for (fn, marks) in (DSL.proofMarks.getState env).toList do
    if let some entry := reviews.find? fn then
      if ← marks.anyM (fun m => matchesContract entry m.proofName) then
        keys := keys.push fn
  Elab.Term.elabTerm (← `(term| ($(quote keys.toList) : List Lean.Name))) none

end C99

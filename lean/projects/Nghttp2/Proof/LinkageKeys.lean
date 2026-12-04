import Nghttp2.Proof.Linkage
import C99.Proof.LinkageOwners

namespace Nghttp2.Proof.Linkage

open C99 C99.Sem C99.Proof.LinkageLookup

set_option maxRecDepth 32000
set_option maxHeartbeats 6000000

def functionKeys : List (List String) := by
  run_tac Lean.Elab.Tactic.liftMetaTactic fun goal => do
    goal.assign (Lean.toExpr (files.map functionNames))
    return []

def prototypeKeys : List (List String) := by
  run_tac Lean.Elab.Tactic.liftMetaTactic fun goal => do
    goal.assign (Lean.toExpr (files.map prototypeNames))
    return []

theorem functionKeys_eq : files.map functionNames = functionKeys := rfl
theorem prototypeKeys_eq : files.map prototypeNames = prototypeKeys := rfl

theorem fnScope (key : String) : prog.fnStatics key =
    (owner key (functionKeys.zip ((List.range 23).map aliases))).getD [] := by
  rw [prog, prog_fnStatics]
  change (owner key ((files.map functionNames).zip (scopes.map Prod.snd))).getD [] = _
  rw [functionKeys_eq]
  rfl

theorem checkSlice {names : TU → List String} {rows : List (List String)}
    (keys : files.map names = rows) (start count : Nat) (p : List String → Bool)
    (checked : ((rows.drop start).take count).all p = true) :
    ((files.drop start).take count).all (fun tu => p (names tu)) = true := by
  rw [← keys, ← List.map_drop, ← List.map_take, List.all_map] at checked
  exact checked

end Nghttp2.Proof.Linkage

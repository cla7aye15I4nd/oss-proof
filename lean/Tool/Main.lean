import Lean
import Semantics.Exec
import Tests.SemDiff

/-!
# `cproof` Architecture Barrier, TCB, and Semantics Audit Tool (`Tool.Main`)

Engineering Guardrail #2: Mechanically enforces the opaque program-logic barrier
directly against compiled `.olean` module import graphs:
- `Logic.Interface` (and submodules) MUST NOT transitively import `Semantics.*`, `Logic.Soundness.*`, or `Spec.*`.
- `<Project>.Code` & `<Project>.Proof` MUST NOT transitively import `Semantics.*` or `Logic.Soundness.*`.
- `<Project>.Math` MUST NOT transitively import `Core.*`, `Semantics.*`, `Logic.*`, or `Spec.*`.
- `check-tcb` verifies TCB line budgets, no `sorryAx`, and only standard axioms (`propext`, `Classical.choice`, `Quot.sound`).
- `test-sem` runs the executable semantics & UB Litmus regression suite.
-/

namespace Tool

open Lean

private def hasPrefix (modName : Name) (pfx : String) : Bool :=
  let s := modName.toString
  s == pfx || s.startsWith (pfx ++ ".")

private def loadTransitiveImports (rootMod : Name) : IO (Array Name) := do
  initSearchPath (← findSysroot)
  let env ← importModules #[{ module := rootMod }] {}
  return env.header.moduleNames

private def checkForbidden (rootMod : Name) (forbidden : List String) : IO (List String) := do
  let mods ← loadTransitiveImports rootMod
  let mut errs : List String := []
  for m in mods do
    for pfx in forbidden do
      if hasPrefix m pfx then
        errs := errs ++ [s!"BARRIER VIOLATION: `{rootMod}` transitively imports forbidden `{m}` (prefix `{pfx}`)"]
  return errs

private def runCheckArch (projects : List String) : IO UInt32 := do
  let mut allErrs : List String := []
  IO.println "[check-arch] Auditing opaque abstraction barrier on compiled .olean graphs..."
  -- 1. Core must never import Semantics, Logic, or Spec.
  allErrs := allErrs ++ (← checkForbidden `Core ["Semantics", "Logic", "Spec"])
  -- 2. Logic.Interface must never import Semantics, Logic.Soundness, or Spec.
  allErrs := allErrs ++ (← checkForbidden `Logic.Interface ["Semantics", "Logic.Soundness", "Spec"])
  -- 3. Semantics must never import Logic or Spec.
  allErrs := allErrs ++ (← checkForbidden `Semantics ["Logic", "Spec"])
  -- 4. Per-project barrier rules:
  for proj in projects do
    let pName := Name.mkSimple proj
    let codeMod := Name.mkStr pName "Code"
    let proofMod := Name.mkStr pName "Proof"
    let mathMod := Name.mkStr pName "Math"
    allErrs := allErrs ++ (← checkForbidden codeMod ["Semantics", "Logic.Soundness"])
    allErrs := allErrs ++ (← checkForbidden proofMod ["Semantics", "Logic.Soundness"])
    allErrs := allErrs ++ (← checkForbidden mathMod ["Core", "Semantics", "Logic", "Spec"])
  if allErrs.isEmpty then
    IO.println s!"[check-arch] OK: All barrier invariants verified ({projects.length} project(s))."
    return 0
  else
    for e in allErrs do
      IO.eprintln e
    return 1

private def allowedAxioms : List Name :=
  [``propext, ``Classical.choice, ``Quot.sound]

private partial def collectAxiomsAux (env : Environment) (decl : Name)
    (visited : NameSet) (axioms : NameSet) : NameSet × NameSet :=
  if visited.contains decl then (visited, axioms)
  else
    let visited := visited.insert decl
    match env.find? decl with
    | none => (visited, axioms)
    | some ci =>
      let axioms := match ci with
        | .axiomInfo _ => axioms.insert decl
        | _ => axioms
      let used := ci.type.getUsedConstants ++
        (ci.value?.map Expr.getUsedConstants |>.getD #[])
      used.foldl (fun (v, a) c => collectAxiomsAux env c v a) (visited, axioms)

private def collectAxioms (env : Environment) (decl : Name) : NameSet :=
  (collectAxiomsAux env decl {} {}).2

private def countFileLines (path : System.FilePath) : IO Nat := do
  let content ← IO.FS.readFile path
  return (content.splitOn "\n").length

private def tcbFiles : List String :=
  [ "lean/Core/Types.lean"
  , "lean/Core/IR.lean"
  , "lean/Core/Contract.lean"
  , "lean/Semantics/Value.lean"
  , "lean/Semantics/Mem.lean"
  , "lean/Semantics/OS.lean"
  , "lean/Semantics/Step.lean"
  , "lean/Spec/ContractSafety.lean"
  ]

private def maxTcbLines : Nat := 2000

private def runCheckTcb (project : String) : IO UInt32 := do
  initSearchPath (← findSysroot)
  -- 1. Check TCB line budget.
  let mut totalLines : Nat := 0
  for f in tcbFiles do
    let n ← countFileLines f
    totalLines := totalLines + n
  IO.println s!"[check-tcb] Trusted kernel LOC: {totalLines} / {maxTcbLines}"
  if totalLines > maxTcbLines then
    IO.eprintln s!"[check-tcb] FAIL: TCB line count {totalLines} exceeds budget {maxTcbLines}"
    return 1
  -- 2. Check final theorem axioms for `<Project>.FinalTheorem`.
  let rootMod := Name.mkStr (Name.mkSimple project) "FinalTheorem"
  let thmName := Name.mkStr (Name.mkStr (Name.mkSimple project) "Final") "safety"
  let env ← importModules #[{ module := rootMod }] {}
  match env.find? thmName with
  | none =>
    IO.eprintln s!"[check-tcb] FAIL: theorem `{thmName}` not found in `{rootMod}`"
    return 1
  | some _ =>
    let axs := collectAxioms env thmName
    let mut bad : List Name := []
    for a in axs do
      if !allowedAxioms.contains a then
        bad := bad ++ [a]
    if bad.isEmpty then
      IO.println s!"[check-tcb] OK: `{thmName}` uses only standard axioms (no sorry)."
      return 0
    else
      IO.eprintln s!"[check-tcb] FAIL: `{thmName}` depends on non-standard axioms: {bad}"
      return 1

private def runTestSem : IO UInt32 := do
  let cases := Semantics.Exec.runLitmusSuite
  let mut failed : Nat := 0
  for c in cases do
    let tag := if c.passed then "PASS" else "FAIL"
    IO.println s!"[test-sem] [{tag}] {c.name} ({c.detail})"
    if !c.passed then failed := failed + 1
  if failed == 0 then
    IO.println s!"[test-sem] OK: {cases.length}/{cases.length} semantic Litmus checks passed."
    return 0
  else
    IO.eprintln s!"[test-sem] FAIL: {failed}/{cases.length} semantic Litmus checks failed."
    return 1

/-- Compile and execute one C file with Clang ASan/UBSan (+ `-O2` for non-UB) and compare against `Semantics.Exec`. -/
private def runOneDiff (ccCmd : String) (workDir : System.FilePath) (pol : Semantics.SemPolicy)
    (tagPrefix name : String) (cPath : System.FilePath) (tu : Core.TranslationUnit)
    (expectUB : Bool) (expectedExit? : Option Int := none)
    (expectedUBSubstr? : Option String := none) : IO Bool := do
  let binPath := workDir / s!"{tagPrefix}_{name}.bin"
  let ccOut ← IO.Process.output {
    cmd := ccCmd
    args := #["-O0", "-g", "-fsanitize=address,undefined,float-divide-by-zero",
              "-fsanitize-address-use-after-scope", "-fno-sanitize-recover=all",
              "-Wno-unused-variable", "-Wno-unused-value", "-Wno-unreachable-code",
              "-Wno-parentheses-equality", "-Wno-free-nonheap-object", "-Wno-nonnull",
              "-Wno-trigraphs", cPath.toString, "-o", binPath.toString]
  }
  if ccOut.exitCode != 0 then
    IO.eprintln s!"[diff-test] [FAIL] {tagPrefix}/{name}: clang -O0 compile failed:\n{ccOut.stderr}"
    return false
  let runOut ← IO.Process.output { cmd := binPath.toString, args := #[] }
  let (prog, _) := Core.linkTUs [tu]
  let semRes := Semantics.Exec.runProgram 50000 prog pol ⟨none, "main"⟩ []
  let clangUB := runOut.exitCode != 0 && (!runOut.stderr.isEmpty || runOut.exitCode > 128)
  let mut o2Ok := true
  let mut o2Exit : UInt32 := runOut.exitCode
  if !expectUB then
    let binO2 := workDir / s!"{tagPrefix}_{name}_o2.bin"
    let ccO2 ← IO.Process.output {
      cmd := ccCmd
      args := #["-O2", "-Wno-unused-variable", "-Wno-unused-value", "-Wno-unreachable-code",
                "-Wno-parentheses-equality", "-Wno-free-nonheap-object", "-Wno-nonnull",
                "-Wno-trigraphs", cPath.toString, "-o", binO2.toString]
    }
    if ccO2.exitCode != 0 then
      IO.eprintln s!"[diff-test] [FAIL] {tagPrefix}/{name}: clang -O2 compile failed:\n{ccO2.stderr}"
      return false
    let runO2 ← IO.Process.output { cmd := binO2.toString, args := #[] }
    o2Exit := runO2.exitCode
    o2Ok := (runO2.exitCode == runOut.exitCode)
  let matched : Bool :=
    match expectUB, semRes with
    | true, .ub msg =>
      let reasonOk := match expectedUBSubstr? with
        | some sub => (msg.splitOn sub).length > 1
        | none => true
      clangUB && reasonOk
    | false, .ok (.int .i32 bv) =>
      let expOk := match expectedExit? with | some exp => bv.toInt == exp | none => true
      (!clangUB) && o2Ok && expOk && (runOut.exitCode.toNat == (bv.toNat % 256))
    | _, _ => false
  let tag := if matched then "PASS" else "FAIL"
  IO.println s!"[diff-test] [{tag}] {tagPrefix}/{name}: sem={repr semRes} | clang_O0={runOut.exitCode} clang_O2={o2Exit} clang_ub={clangUB}"
  if !matched then
    IO.eprintln s!"  C file: {cPath}\n  clang stderr:\n{runOut.stderr}"
  return matched

/-- Engineering Guardrail #1: Automated differential test comparing `Semantics.Exec`
against native `clang -O0 -fsanitize=address,undefined,float-divide-by-zero` and `clang -O2`,
covering BOTH Layer-2 `Core.TU -> EmitC` cases AND Forward End-to-End `tests/sem-diff/*.c -> c2lean --core` cases. -/
private def runDiffTest : IO UInt32 := do
  let pol : Semantics.SemPolicy := {}
  let workDir : System.FilePath := "build/diff-test"
  IO.FS.createDirAll workDir
  let ccCmd ← if (← System.FilePath.pathExists "/usr/bin/clang") then pure "/usr/bin/clang" else pure "clang"
  let mut failed : Nat := 0
  let mut total : Nat := 0
  for tc in Semantics.Exec.diffTestCases do
    total := total + 1
    let cSrc := Core.EmitC.emitTU tc.tu
    let cPath := workDir / s!"{tc.name}.c"
    IO.FS.writeFile cPath cSrc
    if !(← runOneDiff ccCmd workDir pol "emitc" tc.name cPath tc.tu tc.expectUB tc.expectedExit?) then
      failed := failed + 1
  for fc in Tests.SemDiff.allCases do
    total := total + 1
    if !(← runOneDiff ccCmd workDir pol "c2lean" fc.name fc.cFile fc.tu fc.expectUB fc.expectedExit? fc.expectedUBSubstr?) then
      failed := failed + 1
  if failed == 0 then
    IO.println s!"[diff-test] OK: {total}/{total} Lean-vs-Clang differential tests matched ({Semantics.Exec.diffTestCases.length} EmitC + {Tests.SemDiff.allCases.length} forward c2lean)."
    return 0
  else
    IO.eprintln s!"[diff-test] FAIL: {failed}/{total} differential tests failed."
    return 1

end Tool

def main (args : List String) : IO UInt32 := do
  match args with
  | "check-arch" :: projects => Tool.runCheckArch projects
  | ["check-tcb", project] => Tool.runCheckTcb project
  | ["test-sem"] => Tool.runTestSem
  | ["diff-test"] => Tool.runDiffTest
  | _ =>
    IO.eprintln "Usage: cproof <check-arch [projects...] | check-tcb <Project> | test-sem | diff-test>"
    return 2

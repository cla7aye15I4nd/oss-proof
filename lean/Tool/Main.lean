import Lean
import Tests.Run
import Tests.IoOracle
import Tests.SemDiff
import Tests.SemanticsLitmus
import Tool.CoreJson

/-!
# `cproof` Architecture Barrier, TCB, and Semantics Audit Tool (`Tool.Main`)

Engineering Guardrail #2: Mechanically enforces the opaque program-logic barrier
directly against compiled `.olean` module import graphs:
- `Logic.Interface` (and submodules) MUST NOT transitively import `Semantics.*`, `Logic.Soundness.*`, or `Spec.*`.
- `<Project>.Code` MUST NOT transitively import `Semantics.*`, `Logic.*`, or `Spec.*`.
- `<Project>.Proof` MUST NOT transitively import `Semantics.*`, `Logic.Soundness.*`, or `Spec.*`.
- `<Project>.Math` MUST NOT transitively import `Core.*`, `Semantics.*`, `Logic.*`, or `Spec.*`.
- `check [--projects P1,P2]` (wired as `lake test`): runs Rust `c2lean`/`diff` unit tests (`-D warnings`),
  opaque-barrier check, semantic Litmus suite, JSON-vs-Lean roundtrip, live local
  Lean-vs-Clang differential suite on `Tests.Run` (the trusted `Semantics.step`), and TCB/axiom audit.
- `diff [opts...]` (`lake test -- diff`): builds `oss-proof` (release) and runs `oss-proof diff`.
- `check-json-eq` and `eval-json-batch` are internal batch hooks called by `oss-proof diff`.
-/

namespace Tool

open Lean

private def hasPrefix (modName : Name) (pfx : String) : Bool :=
  let s := modName.toString
  s == pfx || s.startsWith (pfx ++ ".")

private def isStdlibMod (modName : Name) : Bool :=
  hasPrefix modName "Init" || hasPrefix modName "Std" ||
  hasPrefix modName "Lean" || hasPrefix modName "Lake" ||
  hasPrefix modName "Batteries"

/-- Collect all transitive non-stdlib `.olean` imports by reading only project `.olean` headers
(avoids mapping gigabytes of `Init`/`Lean` stdlib environments). -/
private def loadTransitiveImports (rootMod : Name) : IO (Array Name) := do
  initSearchPath (← findSysroot)
  let mut visited : NameSet := {}
  let mut queue : List Name := [rootMod]
  let mut result : Array Name := #[]
  while !queue.isEmpty do
    match queue with
    | [] => break
    | m :: rest =>
      queue := rest
      if visited.contains m || isStdlibMod m then
        continue
      visited := visited.insert m
      result := result.push m
      let olean ← findOLean m
      let (md, _) ← readModuleData olean
      for imp in md.imports do
        let dep := imp.module
        if !visited.contains dep && !isStdlibMod dep then
          queue := dep :: queue
  return result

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
  -- 1. Core must never import Semantics, Libc, Tests, Logic, or Spec.
  allErrs := allErrs ++ (← checkForbidden `Core ["Semantics", "Libc", "Tests", "Logic", "Spec"])
  -- 2. Logic.Interface must never import Semantics, Libc, Tests, Logic.Soundness, or Spec.
  allErrs := allErrs ++ (← checkForbidden `Logic.Interface ["Semantics", "Libc", "Tests", "Logic.Soundness", "Spec"])
  -- 3. Pure C11 Semantics TCB must never import Libc, Tests, Logic, or Spec.
  allErrs := allErrs ++ (← checkForbidden `Semantics ["Libc", "Tests", "Logic", "Spec"])
  -- 4. Modular Libc specs must never import Tests, Logic, or Spec.
  allErrs := allErrs ++ (← checkForbidden `Libc ["Tests", "Logic", "Spec"])
  -- 5. Per-project barrier rules:
  for proj in projects do
    let pName := Name.mkSimple proj
    let codeMod := Name.mkStr pName "Code"
    let proofMod := Name.mkStr pName "Proof"
    let mathMod := Name.mkStr pName "Math"
    allErrs := allErrs ++ (← checkForbidden codeMod ["Semantics", "Libc", "Tests", "Logic", "Spec"])
    allErrs := allErrs ++ (← checkForbidden proofMod ["Semantics", "Libc", "Tests", "Logic.Soundness", "Spec"])
    allErrs := allErrs ++ (← checkForbidden mathMod ["Core", "Semantics", "Libc", "Tests", "Logic", "Spec"])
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
  , "lean/Core/Unit.lean"
  , "lean/Semantics/Value.lean"
  , "lean/Semantics/Mem.lean"
  , "lean/Semantics/Ext.lean"
  , "lean/Semantics/Eval.lean"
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
  let cases := Tests.SemanticsLitmus.runLitmusSuite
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

/-- Compile and execute one C file with Clang ASan/UBSan (+ `-O2` for non-UB) and compare against `Tests.Run`. -/
private def runOneDiff (ccCmd : String) (workDir : System.FilePath)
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
  let prog := Core.linkTUs [tu]
  let semRes := Tests.Run.runProgram 50000 prog ⟨none, "main"⟩ []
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
  let exitOk (code : Int) : Bool :=
    let expOk := match expectedExit? with | some exp => code == exp | none => true
    (!clangUB) && o2Ok && expOk && (runOut.exitCode.toNat == (code % 256).toNat)
  let matched : Bool :=
    match expectUB, semRes with
    | true, .ub msg =>
      let reasonOk := match expectedUBSubstr? with
        | some sub => (msg.splitOn sub).length > 1
        | none => true
      clangUB && reasonOk
    | false, .ok (.int .i32 bv) => exitOk bv.toInt
    | false, .exited code => exitOk code
    | _, _ => false
  let tag := if matched then "PASS" else "FAIL"
  IO.println s!"[diff-test] [{tag}] {tagPrefix}/{name}: sem={repr semRes} | clang_O0={runOut.exitCode} clang_O2={o2Exit} clang_ub={clangUB}"
  if !matched then
    IO.eprintln s!"  C file: {cPath}\n  clang stderr:\n{runOut.stderr}"
  return matched

/-- Engineering Guardrail #1: Automated differential test comparing `Tests.Run`
against native `clang -O0 -fsanitize=address,undefined,float-divide-by-zero` and `clang -O2`
over forward `tests/sem-diff/*.c -> c2lean --core` cases. -/
private def runDiffTest : IO UInt32 := do
  let workDir : System.FilePath := "build/diff-test"
  IO.FS.createDirAll workDir
  let ccCmd ← if (← System.FilePath.pathExists "/usr/bin/clang") then pure "/usr/bin/clang" else pure "clang"
  let mut failed : Nat := 0
  let mut total : Nat := 0
  for fc in Tests.SemDiff.allCases do
    total := total + 1
    if !(← runOneDiff ccCmd workDir "c2lean" fc.name fc.cFile fc.tu fc.expectUB fc.expectedExit? fc.expectedUBSubstr?) then
      failed := failed + 1
  if failed == 0 then
    IO.println s!"[diff-test] OK: {total}/{total} forward Lean-vs-Clang differential tests matched."
    return 0
  else
    IO.eprintln s!"[diff-test] FAIL: {failed}/{total} differential tests failed."
    return 1

private def runCheckJsonEq (jsonPath semDiffName : String) : IO UInt32 := do
  match Tests.SemDiff.allCases.find? (·.name == semDiffName) with
  | none =>
    IO.eprintln s!"[check-json-eq] unknown test `{semDiffName}`"
    return 1
  | some fc =>
    match ← Tool.CoreJson.loadTUFile jsonPath with
    | .error err =>
      IO.eprintln s!"[check-json-eq] parse error: {err}"
      return 1
    | .ok jtu =>
      if jtu == fc.tu then
        IO.println s!"[check-json-eq] OK: JSON TU == Lean TU ({semDiffName}, {jtu.fns.length} fns)"
        return 0
      else
        IO.eprintln s!"[check-json-eq] FAIL: JSON TU != Lean TU ({semDiffName})"
        return 1

/-- Batch-evaluate standalone Core-IR JSON translation units (Cerberus, GCC-torture, TCC, …) with
`Tests.Run`, i.e. on the trusted `Semantics.step`, in a single Lean process, emitting JSON lines. -/
private def runEvalJsonBatch (batchPath : String) : IO UInt32 := do
  let txt ← IO.FS.readFile batchPath
  match Json.parse txt >>= (·.getArr?) with
  | .error err =>
    IO.eprintln s!"[eval-json-batch] parse error: {err}"
    return 1
  | .ok arr =>
    for entry in arr do
      let name := (entry.getObjValAs? String "name").toOption.getD "?"
      let jpath := (entry.getObjValAs? String "jsonPath").toOption.getD ""
      let fuel := (entry.getObjValAs? Nat "fuel").toOption.getD 200000
      match ← Tool.CoreJson.loadTUFile jpath with
      | .error err =>
        let out := Json.mkObj [("name", Json.str name), ("loadError", Json.str err)]
        IO.println out.compress
      | .ok tu =>
        let tr := Tests.Run.runProgramFull fuel (Core.linkTUs [tu]) ⟨none, "main"⟩ []
        let stdoutHex := Tests.IoOracle.encodeHex tr.stdout
        let fields : List (String × Json) :=
          match tr.result with
          | .ok (.int .i32 bv) =>
            [("status", Json.str "ok"), ("exit", Json.num bv.toInt), ("stdout", Json.str stdoutHex)]
          | .ok _ =>
            [("status", Json.str "ok"), ("exit", Json.num 0), ("stdout", Json.str stdoutHex)]
          | .exited code =>
            [("status", Json.str "ok"), ("exit", Json.num code), ("stdout", Json.str stdoutHex)]
          | .ub msg => [("status", Json.str "ub"), ("msg", Json.str msg)]
          | .outOfFuel => [("status", Json.str "oof")]
        IO.println (Json.mkObj (("name", Json.str name) :: fields)).compress
    return 0

private def findCargoCmd : IO String := do
  let home? ← IO.getEnv "HOME"
  if let some h := home? then
    let p : System.FilePath := s!"{h}/.cargo/bin/cargo"
    if ← p.pathExists then return p.toString
  return "cargo"

private def runRustTests : IO UInt32 := do
  IO.println "[test-tools] Running Rust c2lean unit tests (RUSTFLAGS=\"-D warnings\")..."
  let cargo ← findCargoCmd
  let out ← IO.Process.output {
    cmd := cargo
    args := #["test", "--manifest-path", "tools/Cargo.toml"]
    env := #[("RUSTFLAGS", some "-D warnings")]
  }
  if out.exitCode != 0 then
    IO.eprintln out.stdout
    IO.eprintln out.stderr
    return 1
  IO.println "[test-tools] OK: Rust c2lean unit tests passed."
  return 0

/-- Run `check-tcb` for one project in a fresh child process so the OS reclaims all
`importModules` `.olean` mappings immediately upon exit. -/
private def runCheckTcbIsolated (project : String) : IO UInt32 := do
  let self ← IO.appPath
  let child ← IO.Process.spawn {
    cmd := self.toString
    args := #["_tcb", project]
  }
  child.wait

/-- Build `oss-proof` (release) and run unified external differential tests (`lake test -- diff`). -/
private def runExternalDiff (extraArgs : List String) : IO UInt32 := do
  let cargo ← findCargoCmd
  let b ← IO.Process.spawn {
    cmd := cargo
    args := #["build", "--release", "--manifest-path", "tools/Cargo.toml"]
  }
  if (← b.wait) != 0 then return 1
  let d ← IO.Process.spawn {
    cmd := "tools/target/release/oss-proof"
    args := (#["diff"] ++ extraArgs.toArray)
  }
  return ← d.wait

/-- Build `oss-proof` (release) and run upstream `curl` CLI differential tests (`lake test -- diff-curl`). -/
private def runExternalDiffCurl (extraArgs : List String) : IO UInt32 := do
  let cargo ← findCargoCmd
  let b ← IO.Process.spawn {
    cmd := cargo
    args := #["build", "--release", "--manifest-path", "tools/Cargo.toml"]
  }
  if (← b.wait) != 0 then return 1
  let d ← IO.Process.spawn {
    cmd := "tools/target/release/oss-proof"
    args := (#["diff-curl"] ++ extraArgs.toArray)
  }
  return ← d.wait

private partial def collectJsonPaths (path : System.FilePath) : IO (Array System.FilePath) := do
  if ← path.isDir then
    let entries ← path.readDir
    let mut acc : Array System.FilePath := #[]
    for e in entries do
      let sub ← collectJsonPaths e.path
      acc := acc ++ sub
    return acc
  else if path.extension == some "json" then
    return #[path]
  else
    return #[]

/-- Load one `.json` TU, a `.txt` manifest (one `.json` path per line), or recursively all
`.json` files under a directory, linking incrementally into a `Core.Program`. -/
private def loadProgramFromIrPath (irPath : System.FilePath) : IO (Except String Core.Program) := do
  let mut jsonPaths : Array System.FilePath := #[]
  if ← irPath.isDir then
    jsonPaths ← collectJsonPaths irPath
    jsonPaths := jsonPaths.qsort (fun a b => a.toString < b.toString)
  else if irPath.extension == some "json" then
    jsonPaths := #[irPath]
  else
    let txt ← IO.FS.readFile irPath
    let baseDir := irPath.parent.getD "."
    for raw in txt.splitOn "\n" do
      let line := raw.trimAscii.toString
      if !line.isEmpty && !line.startsWith "#" then
        let p : System.FilePath := line
        if p.isAbsolute || (← p.pathExists) then
          jsonPaths := jsonPaths.push p
        else
          jsonPaths := jsonPaths.push (baseDir / p)
  if jsonPaths.isEmpty then
    return .error s!"no Core-IR JSON files found under `{irPath}`"
  let mut tags : Core.TypeEnv := {}
  let mut globalsMap : Std.TreeMap Core.SymRef Core.GlobalDef := {}
  let mut fnsArr : Array Core.FnDef := #[]
  let mut fnIndex : Std.TreeMap Core.SymRef Core.FnDef := {}
  let mut extProtosArr : Array Core.FnProto := #[]
  for jp in jsonPaths do
    match ← Tool.CoreJson.loadTUFile jp.toString with
    | .error err => return .error s!"failed to load `{jp}`: {err}"
    | .ok tu =>
      for r in tu.tags do
        tags := tags.insertIfNew r.tag r
      for g in tu.globals do
        -- Prefer definitions with explicit initializers over bare tentative declarations.
        match globalsMap[g.sym]? with
        | none => globalsMap := globalsMap.insert g.sym g
        | some prev =>
          if (g.init?.isSome || g.initBytes?.isSome) &&
             !(prev.init?.isSome || prev.initBytes?.isSome) then
            globalsMap := globalsMap.insert g.sym g
      for f in tu.fns do
        if !fnIndex.contains f.sym then
          fnIndex := fnIndex.insert f.sym f
          fnsArr := fnsArr.push f
      for ep in tu.extProtos do
        extProtosArr := extProtosArr.push ep
  let globalsList := globalsMap.toList.map (·.2)
  IO.eprintln s!"[run-curl-worker] Loaded {jsonPaths.size} TUs ({fnsArr.size} fns, {globalsList.length} globals)"
  return .ok {
    tags := tags
    globals := globalsList
    fns := fnsArr.toList
    fnIndex := fnIndex
    extProtos := extProtosArr.toList
  }

/-- Persistent `Semantics.step` worker loop serving `oss-proof diff-curl` / `oss-proof run-curl`. -/
private def runCurlWorker (args : List String) : IO UInt32 := do
  let rec parseOpts (ir? : Option String) (maxStack : Nat) : List String → Except String (String × Nat)
    | [] =>
      match ir? with
      | some p => .ok (p, maxStack)
      | none => .error "missing required --ir <path>"
    | "--ir" :: p :: rest => parseOpts (some p) maxStack rest
    | "--max-stack" :: n :: rest =>
      match n.toNat? with
      | some v => parseOpts ir? v rest
      | none => .error s!"invalid --max-stack: {n}"
    | other :: _ => .error s!"unknown option: {other}"
  match parseOpts none 256 args with
  | .error err =>
    IO.eprintln s!"[run-curl-worker] {err}"
    return 2
  | .ok (irStr, maxStack) =>
    match ← loadProgramFromIrPath irStr with
    | .error err =>
      IO.eprintln s!"[run-curl-worker] {err}"
      return 1
    | .ok prog =>
      match Tests.IoOracle.prepareProgram prog ⟨none, "main"⟩ maxStack with
      | .error err =>
        IO.eprintln s!"[run-curl-worker] prepareProgram failed: {err}"
        return 1
      | .ok pp =>
        Tests.IoOracle.runWorkerLoop pp

/-- Unified verification gate (`lake test` / `lake exe cproof check [Project...]`).
Runs Rust unit tests (`-D warnings`), opaque-barrier audit, operational UB Litmus suite,
4 checked-in Lean-vs-Clang + JSON roundtrip fixtures, all `tests/sem-diff/*.c` tests
on `Semantics.step` against Clang via `oss-proof diff`, and per-project
isolated TCB + axiom audit. -/
private def runCheck (projects : List String) : IO UInt32 := do
  if (← runRustTests) != 0 then return 1
  if (← runCheckArch projects) != 0 then return 1
  if (← runTestSem) != 0 then return 1
  if (← runDiffTest) != 0 then return 1
  if (← runExternalDiff ["--only", "corpus", "--suites", "local", "--strict"]) != 0 then
    return 1
  for proj in projects do
    if (← runCheckTcbIsolated proj) != 0 then return 1
  return 0

end Tool

def main (args : List String) : IO UInt32 := do
  match args with
  | [] => Tool.runCheck []
  | "check" :: "--projects" :: _ :: "diff" :: rest => Tool.runExternalDiff rest
  | "check" :: "diff" :: rest => Tool.runExternalDiff rest
  | "diff" :: rest => Tool.runExternalDiff rest
  | "check" :: "--projects" :: _ :: "diff-curl" :: rest => Tool.runExternalDiffCurl rest
  | "check" :: "diff-curl" :: rest => Tool.runExternalDiffCurl rest
  | "diff-curl" :: rest => Tool.runExternalDiffCurl rest
  | "run-curl-worker" :: rest => Tool.runCurlWorker rest
  | "check" :: "--projects" :: defCsv :: [] =>
    let projs := (defCsv.splitOn ",").filter (!·.isEmpty)
    Tool.runCheck projs
  | "check" :: "--projects" :: _ :: explicitProjs => Tool.runCheck explicitProjs
  | "check" :: projects => Tool.runCheck projects
  | ["_tcb", project] => Tool.runCheckTcb project
  | ["check-json-eq", jsonPath, name] => Tool.runCheckJsonEq jsonPath name
  | ["eval-json-batch", batchPath] => Tool.runEvalJsonBatch batchPath
  | _ =>
    IO.eprintln "Usage: cproof <check [--projects P1,P2] [Project...] | diff [opts...] | check-json-eq <json> <name> | eval-json-batch <batch.json>>"
    return 2

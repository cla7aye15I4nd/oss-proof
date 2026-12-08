import Lean
import Exec.Ref
import Exec.Cli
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
  opaque-barrier check, 47-case semantic Litmus suite, JSON-vs-Lean roundtrip, live local
  Lean-vs-Clang differential suite with `Exec.Ref == Exec.Cli` parity, and TCB/axiom audit.
- `diff [opts...]` (`lake test -- diff`): builds `oss-proof` (release) and runs `oss-proof diff`.
- `run-cli`, `check-json-eq`, and `eval-json-batch` are internal batch hooks called by `oss-proof diff`.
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
  -- 1. Core must never import Semantics, Libc, Exec, Logic, or Spec.
  allErrs := allErrs ++ (← checkForbidden `Core ["Semantics", "Libc", "Exec", "Logic", "Spec"])
  -- 2. Logic.Interface must never import Semantics, Libc, Exec, Logic.Soundness, or Spec.
  allErrs := allErrs ++ (← checkForbidden `Logic.Interface ["Semantics", "Libc", "Exec", "Logic.Soundness", "Spec"])
  -- 3. Pure C11 Semantics TCB must never import Libc, Exec, Logic, or Spec.
  allErrs := allErrs ++ (← checkForbidden `Semantics ["Libc", "Exec", "Logic", "Spec"])
  -- 4. Modular Libc specs must never import Exec, Logic, or Spec.
  allErrs := allErrs ++ (← checkForbidden `Libc ["Exec", "Logic", "Spec"])
  -- 5. Per-project barrier rules:
  for proj in projects do
    let pName := Name.mkSimple proj
    let codeMod := Name.mkStr pName "Code"
    let proofMod := Name.mkStr pName "Proof"
    let mathMod := Name.mkStr pName "Math"
    allErrs := allErrs ++ (← checkForbidden codeMod ["Semantics", "Libc", "Exec", "Logic", "Spec"])
    allErrs := allErrs ++ (← checkForbidden proofMod ["Semantics", "Libc", "Exec", "Logic.Soundness", "Spec"])
    allErrs := allErrs ++ (← checkForbidden mathMod ["Core", "Semantics", "Libc", "Exec", "Logic", "Spec"])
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

private def maxTcbLines : Nat := 1800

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
  let prog := Core.linkTUs [tu]
  let semRes := Exec.Ref.runProgram 50000 prog pol ⟨none, "main"⟩ []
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
against native `clang -O0 -fsanitize=address,undefined,float-divide-by-zero` and `clang -O2`
over forward `tests/sem-diff/*.c -> c2lean --core` cases. -/
private def runDiffTest : IO UInt32 := do
  let pol : Semantics.SemPolicy := {}
  let workDir : System.FilePath := "build/diff-test"
  IO.FS.createDirAll workDir
  let ccCmd ← if (← System.FilePath.pathExists "/usr/bin/clang") then pure "/usr/bin/clang" else pure "clang"
  let mut failed : Nat := 0
  let mut total : Nat := 0
  for fc in Tests.SemDiff.allCases do
    total := total + 1
    if !(← runOneDiff ccCmd workDir pol "c2lean" fc.name fc.cFile fc.tu fc.expectUB fc.expectedExit? fc.expectedUBSubstr?) then
      failed := failed + 1
  if failed == 0 then
    IO.println s!"[diff-test] OK: {total}/{total} forward Lean-vs-Clang differential tests matched."
    return 0
  else
    IO.eprintln s!"[diff-test] FAIL: {failed}/{total} differential tests failed."
    return 1

private def hexNib (c : Char) : Option Nat :=
  if '0' ≤ c && c ≤ '9' then some (c.toNat - '0'.toNat)
  else if 'a' ≤ c && c ≤ 'f' then some (10 + c.toNat - 'a'.toNat)
  else if 'A' ≤ c && c ≤ 'F' then some (10 + c.toNat - 'A'.toNat)
  else none

private def decodeHexBytes (s : String) : Except String ByteArray :=
  let rec go (cs : List Char) (acc : Array UInt8) : Except String ByteArray :=
    match cs with
    | [] => .ok (ByteArray.mk acc)
    | [c] => .error s!"odd-length hex string ending at `{c}`"
    | h :: l :: rest =>
      match hexNib h, hexNib l with
      | some hi, some lo => go rest (acc.push (UInt8.ofNat (hi * 16 + lo)))
      | _, _ => .error s!"invalid hex characters `{h}{l}`"
  go s.toList (Array.mkEmpty (s.length / 2))

private def parseByteField (j : Json) (hexKey strKey : String) : Except String ByteArray :=
  match j.getObjValAs? String hexKey with
  | .ok hs => decodeHexBytes hs
  | .error _ =>
    match j.getObjValAs? String strKey with
    | .ok s => .ok s.toUTF8
    | .error err => .error err

private def parseCliCase (j : Json) : Except String (String × Exec.Cli.CliConfig × Int × ByteArray × ByteArray × Bool) := do
  let name ← j.getObjValAs? String "name"
  let argv ← (← (← j.getObjVal? "argv").getArr?).toList.mapM (·.getStr?)
  let expExit ← j.getObjValAs? Int "expectedExit"
  let expOut ← parseByteField j "expectedStdoutHex" "expectedStdout"
  let expErr ← parseByteField j "expectedStderrHex" "expectedStderr"
  let checkErr ← match j.getObjValAs? Bool "checkStderr" with | .ok b => pure b | .error _ => pure true
  let roFiles ← match j.getObjVal? "roFilesHex" with
    | .ok arrJ =>
      (← arrJ.getArr?).toList.mapM fun pair => do
        let pa ← pair.getArr?
        if h : pa.size = 2 then
          pure (← pa[0].getStr?, ← decodeHexBytes (← pa[1].getStr?))
        else throw "roFilesHex entry expected 2 elements"
    | .error _ =>
      match j.getObjVal? "roFiles" with
      | .ok arrJ =>
        (← arrJ.getArr?).toList.mapM fun pair => do
          let pa ← pair.getArr?
          if h : pa.size = 2 then
            pure (← pa[0].getStr?, (← pa[1].getStr?).toUTF8)
          else throw "roFiles entry expected 2 elements"
      | .error _ => pure []
  let validDirs ← match j.getObjVal? "validDirs" with
    | .ok arrJ => (← arrJ.getArr?).toList.mapM (·.getStr?)
    | .error _ => pure ["/tmp"]
  let envVars ← match j.getObjVal? "envVars" with
    | .ok arrJ =>
      (← arrJ.getArr?).toList.mapM fun pair => do
        let pa ← pair.getArr?
        if h : pa.size = 2 then
          pure (← pa[0].getStr?, ← pa[1].getStr?)
        else throw "envVars entry expected 2 elements"
    | .error _ => pure [("HOME", "/tmp/cproof_empty_home"), ("LC_ALL", "C"), ("PATH", "/usr/bin:/bin")]
  let stdinData ← match parseByteField j "stdinHex" "stdinData" with
    | .ok bs => pure bs
    | .error _ => pure ByteArray.empty
  return (name, { argv, envVars, roFiles, validDirs, stdinData }, expExit, expOut, expErr, checkErr)

private def bytesPreview (bs : ByteArray) : String :=
  match String.fromUTF8? bs with
  | some s => reprStr (s.take 240).toString
  | none => s!"<non-utf8 {bs.size} bytes>"

/-- Execute a real multi-TU C binary (loaded from `--core-json` manifest) in `Exec.Cli`
against a JSON suite of CLI test cases and verify exit code (mod 256), raw stdout bytes,
raw stderr bytes, and zero UB. -/
private def runCliSuite (manifestPath casesPath : String) : IO UInt32 := do
  let mTxt ← IO.FS.readFile manifestPath
  let paths : List String := (mTxt.splitOn "\n").map (fun s => s.trimAscii.toString) |>.filter (fun s => !s.isEmpty)
  let mut tus : List Core.TranslationUnit := []
  for p in paths do
    match ← Tool.CoreJson.loadTUFile p with
    | .error err =>
      IO.eprintln s!"[run-cli] FAIL loading `{p}`: {err}"
      return 1
    | .ok tu => tus := tu :: tus
  tus := tus.reverse
  IO.println s!"[run-cli] Loaded {tus.length} Core-IR translation units."
  match Exec.Cli.initCliProgram tus with
  | .error err =>
    IO.eprintln s!"[run-cli] FAIL initializing program globals: {err}"
    return 1
  | .ok prep =>
    IO.println s!"[run-cli] Initialized program ({prep.ip.prog.fns.length} fns, {prep.ip.prog.globals.length} globals, {prep.ip.prog.tags.length} tags)."
    let cTxt ← IO.FS.readFile casesPath
    match Json.parse cTxt >>= (·.getArr?) with
    | .error err =>
      IO.eprintln s!"[run-cli] FAIL parsing cases JSON `{casesPath}`: {err}"
      return 1
    | .ok arr =>
      let mut failed : Nat := 0
      let mut passed : Nat := 0
      for cj in arr do
        match parseCliCase cj with
        | .error err =>
          IO.eprintln s!"[run-cli] FAIL decoding case: {err}"
          failed := failed + 1
        | .ok (name, cfg, expExit, expOut, expErr, checkErr) =>
          let res := Exec.Cli.runCli prep cfg 5000000
          let exitOk := match res.exitCode? with
            | some code =>
              let got8 := ((code % 256) + 256) % 256
              let exp8 := ((expExit % 256) + 256) % 256
              got8 == exp8 && res.ubMsg?.isNone && !res.outOfFuel
            | none => false
          let outOk := res.stdout == expOut
          let errOk := !checkErr || res.stderr == expErr
          if exitOk && outOk && errOk then
            passed := passed + 1
            IO.println s!"[run-cli] [PASS] {name}: exit={expExit} steps={res.steps} out={res.stdout.size}B err={res.stderr.size}B"
          else
            failed := failed + 1
            IO.eprintln s!"[run-cli] [FAIL] {name}: exit={repr res.exitCode?} (exp={expExit}) ub={repr res.ubMsg?} oof={res.outOfFuel} steps={res.steps}"
            if !outOk then
              IO.eprintln s!"  stdout mismatch (got {res.stdout.size}B vs exp {expOut.size}B):\n  GOT: {bytesPreview res.stdout}\n  EXP: {bytesPreview expOut}"
            if !errOk then
              IO.eprintln s!"  stderr mismatch (got {res.stderr.size}B vs exp {expErr.size}B):\n  GOT: {bytesPreview res.stderr}\n  EXP: {bytesPreview expErr}"
      if failed == 0 then
        IO.println s!"[run-cli] OK: {passed}/{passed} real CLI differential tests matched identically!"
        return 0
      else
        IO.eprintln s!"[run-cli] FAIL: {failed}/{passed + failed} real CLI tests failed."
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

/-- Cross-check `Exec.Cli` against `Exec.Ref` on all forward `Tests.SemDiff.allCases`. -/
private def runCheckCliParity : IO UInt32 := do
  let pol : Semantics.SemPolicy := {}
  let mut failed : Nat := 0
  let mut total : Nat := 0
  for fc in Tests.SemDiff.allCases do
    total := total + 1
    let prog := Core.linkTUs [fc.tu]
    let execRes := Exec.Ref.runProgram 50000 prog pol ⟨none, "main"⟩ []
    let cliOk : Bool :=
      match Exec.Cli.initCliProgram [fc.tu] with
      | .error _ => false
      | .ok prep =>
        let r := Exec.Cli.runCli prep { argv := ["prog"] } 50000 pol
        match execRes with
        | .ok (.int .i32 bv) => r.ubMsg?.isNone && !r.outOfFuel && r.exitCode? == some bv.toInt
        | .ub _ => r.ubMsg?.isSome
        | _ => false
    if !cliOk then
      failed := failed + 1
      IO.eprintln s!"[check-cli-parity] [FAIL] {fc.name}: exec={repr execRes}"
  if failed == 0 then
    IO.println s!"[check-cli-parity] OK: {total}/{total} forward sem-diff cases match between Exec.Cli and Exec.Ref."
    return 0
  else
    IO.eprintln s!"[check-cli-parity] FAIL: {failed}/{total} cases diverged between Exec.Cli and Exec.Ref."
    return 1

private def bytesToHex (bs : ByteArray) : String :=
  let hexDigit (n : Nat) : Char :=
    if n < 10 then Char.ofNat ('0'.toNat + n) else Char.ofNat ('a'.toNat + (n - 10))
  Id.run do
    let mut s := ""
    for b in bs.data do
      let n := b.toNat
      s := s.push (hexDigit (n / 16))
      s := s.push (hexDigit (n % 16))
    return s

/-- Batch-evaluate standalone Core-IR JSON translation units (Cerberus, GCC-torture, TCC, Csmith, etc.)
under TCB `Semantics.Exec` and/or `Semantics.CliExec` in a single Lean process, emitting JSON lines. -/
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
      let mode := (entry.getObjValAs? String "mode").toOption.getD "both"
      let strictC11 := (entry.getObjValAs? Bool "strictC11").toOption.getD false
      let pol : Semantics.SemPolicy := { allowC2yZeroLen := !strictC11 }
      match ← Tool.CoreJson.loadTUFile jpath with
      | .error err =>
        let out := Json.mkObj [("name", Json.str name), ("loadError", Json.str err)]
        IO.println out.compress
      | .ok tu =>
        let mut fields : List (String × Json) := [("name", Json.str name)]
        if mode == "both" || mode == "exec" then
          let prog := Core.linkTUs [tu]
          let res := Exec.Ref.runProgram fuel prog pol ⟨none, "main"⟩ []
          match res with
          | .ok (.int .i32 bv) =>
            fields := fields ++ [("execStatus", Json.str "ok"), ("execExit", Json.num bv.toInt)]
          | .ok _ =>
            fields := fields ++ [("execStatus", Json.str "ok"), ("execExit", Json.num 0)]
          | .ub msg =>
            fields := fields ++ [("execStatus", Json.str "ub"), ("execMsg", Json.str msg)]
          | .outOfFuel =>
            fields := fields ++ [("execStatus", Json.str "oof")]
        if mode == "both" || mode == "cli" then
          match Exec.Cli.initCliProgram [tu] with
          | .error err =>
            fields := fields ++ [("cliStatus", Json.str "ub"), ("cliMsg", Json.str err)]
          | .ok prep =>
            let r := Exec.Cli.runCli prep { argv := ["prog"] } fuel pol
            if r.outOfFuel then
              fields := fields ++ [("cliStatus", Json.str "oof")]
            else match r.ubMsg?, r.exitCode? with
              | some msg, _ =>
                fields := fields ++ [("cliStatus", Json.str "ub"), ("cliMsg", Json.str msg), ("cliOutHex", Json.str (bytesToHex r.stdout))]
              | none, some code =>
                fields := fields ++ [("cliStatus", Json.str "ok"), ("cliExit", Json.num code), ("cliOutHex", Json.str (bytesToHex r.stdout))]
              | none, none =>
                fields := fields ++ [("cliStatus", Json.str "ub"), ("cliMsg", Json.str "missing exit")]
        IO.println (Json.mkObj fields).compress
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

/-- Unified verification gate (`lake test` / `lake exe cproof check [Project...]`).
Runs Rust unit tests (`-D warnings`), opaque-barrier audit, operational UB Litmus suite,
4 checked-in Lean-vs-Clang + JSON roundtrip fixtures, all 52 `tests/sem-diff/*.c` tests
under BOTH `Semantics.Exec` and `Semantics.CliExec` via `oss-proof diff`, and per-project
isolated TCB + axiom audit. -/
private def runCheck (projects : List String) : IO UInt32 := do
  if (← runRustTests) != 0 then return 1
  if (← runCheckArch projects) != 0 then return 1
  if (← runTestSem) != 0 then return 1
  if (← runDiffTest) != 0 then return 1
  if (← runCheckCliParity) != 0 then return 1
  if (← runExternalDiff ["--only", "corpus", "--suites", "local", "--mode", "both", "--strict"]) != 0 then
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
  | "check" :: "--projects" :: defCsv :: [] =>
    let projs := (defCsv.splitOn ",").filter (!·.isEmpty)
    Tool.runCheck projs
  | "check" :: "--projects" :: _ :: explicitProjs => Tool.runCheck explicitProjs
  | "check" :: projects => Tool.runCheck projects
  | ["_tcb", project] => Tool.runCheckTcb project
  | ["run-cli", manifestPath, casesPath] => Tool.runCliSuite manifestPath casesPath
  | ["check-json-eq", jsonPath, name] => Tool.runCheckJsonEq jsonPath name
  | ["eval-json-batch", batchPath] => Tool.runEvalJsonBatch batchPath
  | _ =>
    IO.eprintln "Usage: cproof <check [--projects P1,P2] [Project...] | diff [opts...] | run-cli <manifest> <cases.json> | check-json-eq <json> <name> | eval-json-batch <batch.json>>"
    return 2

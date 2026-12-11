import Lean
import CoreLoader
import Tests.Run
import Tests.IoOracle
import Tests.SemDiff
import Tests.SemanticsLitmus

/-!
# `cproof` Architecture Barrier, TCB, and Semantics Audit Tool (`Tool.Main`)

Engineering Guardrail #2: Mechanically enforces the opaque program-logic barrier
directly against compiled `.olean` module import graphs:
- `Logic.Interface` (and submodules) MUST NOT transitively import `Semantics.*`, `Logic.Soundness.*`, or `Spec.*`.
- The trusted layers (`Core`, `CoreLoader`, `Semantics`, `Libc`, `Spec`), compiled C, project `Code`/`Math`
  and the first-order logic (`Logic.Interface`, `Logic.Soundness`) MUST NOT import a Lean package
  (`Iris`, `Batteries`, `Qq`) or the Iris-based logic (`Logic.Lang`, `Logic.Heap`, `Logic.WP`, `Logic.Adequacy`).
- The Iris-based logic MUST NOT import `Libc`, `Tests`, `Tool`, compiled C or a project.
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
  hasPrefix modName "Lean" || hasPrefix modName "Lake"

/-- Module prefixes of the pinned Lean packages of `lakefile.toml`. Only the Iris-based logic may
import them. -/
private def packagePrefixes : List String := ["Iris", "Batteries", "Qq"]

/-- Module prefixes of the Iris-based program logic. -/
private def irisLogicPrefixes : List String :=
  ["Logic.Notation", "Logic.Lang", "Logic.Heap", "Logic.WP", "Logic.Adequacy", "Logic.Contract",
    "Logic.Libc", "Logic.Auto"]

/-- Root modules of the Iris-based program logic whose import closure must not contain the libc
model: the rules and the adequacy theorem are proved for every external model. -/
private def irisLogicRoots : List Name := [`Logic.Contract, `Logic.WP.Ext, `Logic.Auto]

/-- Modules of the Iris-based logic that together import all the others: the libc facts (alone
to import the libc model) and the symbolic executor. -/
private def irisLogicTops : List Name := [`Logic.Libc, `Logic.Auto]

/-- Projects with proofs on the Iris-based logic, in the modules `<Project>.IrisProof[.*]`. -/
private def irisProofProjects : List String := ["Curl"]

/-- The root module of the proofs of `project` on the Iris-based logic. -/
private def irisProofMod (project : String) : Name :=
  Name.mkStr (Name.mkSimple project) "IrisProof"

/-- Collect all transitive non-stdlib `.olean` imports by reading only project `.olean` headers
(avoids mapping gigabytes of `Init`/`Lean` stdlib environments). A module of a Lean package is
reported, but its own imports are not followed. -/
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
      if packagePrefixes.any (hasPrefix m) then
        continue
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
  -- No trusted layer, no compiled C and no part of the first-order logic depends on a Lean package.
  let pkgs := packagePrefixes
  -- 1. Core and CoreLoader must never import Semantics, Libc, Tests, Logic, or Spec.
  allErrs := allErrs ++ (← checkForbidden `Core (["Semantics", "Libc", "Tests", "Logic", "Spec"] ++ pkgs))
  allErrs := allErrs ++ (← checkForbidden `CoreLoader (["Semantics", "Libc", "Tests", "Logic", "Spec"] ++ pkgs))
  -- 2. Logic.Interface must never import Semantics, Libc, Tests, Logic.Soundness, or Spec.
  allErrs := allErrs ++ (← checkForbidden `Logic.Interface
    (["Semantics", "Libc", "Tests", "Logic.Soundness", "Spec"] ++ irisLogicPrefixes ++ pkgs))
  -- 2b. The first-order soundness proofs stay independent of the Iris-based logic.
  allErrs := allErrs ++ (← checkForbidden `Logic.Soundness (["Tests", "Tool"] ++ irisLogicPrefixes ++ pkgs))
  -- 2c. The Iris-based logic sees the semantics, the statement and the first-order heap model, but
  -- neither the libc model, nor the executors, nor any program.
  for root in irisLogicRoots do
    allErrs := allErrs ++ (← checkForbidden root (["Libc", "Tests", "Tool", "Musl"] ++ projects))
  for top in irisLogicTops do
    allErrs := allErrs ++ (← checkForbidden top (["Tests", "Tool", "Musl"] ++ projects))
  -- 3. Pure C11 Semantics TCB must never import Libc, Tests, Logic, or Spec.
  allErrs := allErrs ++ (← checkForbidden `Semantics (["Libc", "Tests", "Logic", "Spec"] ++ pkgs))
  -- 3b. The theorem statement sees the IR and the semantics only.
  allErrs := allErrs ++ (← checkForbidden `Spec.ContractSafety (["Libc", "Tests", "Logic"] ++ pkgs))
  -- 4. Modular Libc specs must never import Tests, Logic, or Spec.
  allErrs := allErrs ++ (← checkForbidden `Libc (["Tests", "Logic", "Spec"] ++ pkgs))
  -- 4b. Compiled musl C library (`Musl.All`) is ordinary Core-IR code (0 Kernel/Libc TCB).
  allErrs := allErrs ++ (← checkForbidden `Musl.All (["Semantics", "Libc", "Tests", "Logic", "Spec"] ++ pkgs))
  allErrs := allErrs ++ (← checkForbidden `Musl.Glibc (["Semantics", "Libc", "Tests", "Logic", "Spec"] ++ pkgs))
  -- 5. Per-project barrier rules:
  for proj in projects do
    let pName := Name.mkSimple proj
    let codeMod := Name.mkStr pName "Code"
    let mathMod := Name.mkStr pName "Math"
    allErrs := allErrs ++ (← checkForbidden codeMod (["Semantics", "Libc", "Tests", "Logic", "Spec"] ++ pkgs))
    allErrs := allErrs ++ (← checkForbidden mathMod (["Core", "Semantics", "Libc", "Tests", "Logic", "Spec"] ++ pkgs))
    -- Proofs on the Iris-based logic see the logic and the code, never the executors.
    if irisProofProjects.contains proj then
      allErrs := allErrs ++ (← checkForbidden (irisProofMod proj) ["Tests", "Tool"])
  if allErrs.isEmpty then
    IO.println s!"[check-arch] OK: All barrier invariants verified ({projects.length} project(s))."
    return 0
  else
    for e in allErrs do
      IO.eprintln e
    return 1

private def allowedAxioms : List Name :=
  [``propext, ``Classical.choice, ``Quot.sound]

/-- The axioms in the dependency closure of `decl`: every constant reachable through types, the
bodies of definitions, theorems and opaque constants, constructors and recursors, in this
repository and in every Lean package it depends on (the closure `#print axioms` reports, walked
here without relying on data stored in `.olean` files). -/
private def collectAxioms (env : Environment) (decls : Array Name) : NameSet := Id.run do
  let mut visited : NameSet := {}
  let mut axioms : NameSet := {}
  let mut todo : Array Name := decls
  while !todo.isEmpty do
    let c := todo.back!
    todo := todo.pop
    if visited.contains c then
      continue
    visited := visited.insert c
    match env.find? c with
    | none => pure ()
    | some ci =>
      let exprs : List Expr := match ci with
        | .axiomInfo v => [v.type]
        | .defnInfo v => [v.type, v.value]
        | .thmInfo v => [v.type, v.value]
        | .opaqueInfo v => [v.type, v.value]
        | .quotInfo v => [v.type]
        | .ctorInfo v => [v.type]
        | .recInfo v => [v.type]
        | .inductInfo v => [v.type]
      if let .axiomInfo _ := ci then
        axioms := axioms.insert c
      if let .inductInfo v := ci then
        todo := todo ++ v.ctors.toArray
      for e in exprs do
        todo := todo ++ e.getUsedConstants
  return axioms

/-- Report whether theorem `thmName` of module `rootMod` depends on standard axioms only. -/
private def checkTheoremAxioms (rootMod thmName : Name) : IO UInt32 := do
  let env ← importModules #[{ module := rootMod }] {}
  match env.find? thmName with
  | none =>
    IO.eprintln s!"[check-tcb] FAIL: theorem `{thmName}` not found in `{rootMod}`"
    return 1
  | some _ =>
    let bad := (collectAxioms env #[thmName]).toList.filter (!allowedAxioms.contains ·)
    if bad.isEmpty then
      IO.println s!"[check-tcb] OK: `{thmName}` uses only standard axioms (no sorry)."
      return 0
    else
      IO.eprintln s!"[check-tcb] FAIL: `{thmName}` depends on non-standard axioms: {bad}"
      return 1

/-- Axiom audit of the Iris-based logic and of the proofs on it (`cproof _logic [Project...]`):
every declaration of every module of the logic, so that a rule is covered whether or not a proof
uses it yet, and every declaration of `<Project>.IrisProof[.*]` of the given projects that have
such proofs. The axiom closure runs through `iris-lean`, `batteries` and `Qq`. -/
private def runCheckLogicAxioms (projects : List String) : IO UInt32 := do
  initSearchPath (← findSysroot)
  let proofPrefixes := (projects.filter irisProofProjects.contains).map
    fun p => (irisProofMod p).toString
  let roots := irisLogicTops ++ proofPrefixes.map String.toName
  let env ← importModules (roots.map fun m => { module := m }).toArray {}
  let mods := env.header.moduleNames
  let declsOf (prefixes : List String) : Array Name :=
    env.constants.fold (init := (#[] : Array Name)) fun acc c _ =>
      match env.getModuleIdxFor? c with
      | some idx =>
        if prefixes.any (hasPrefix (mods.getD idx.toNat .anonymous) ·) then acc.push c else acc
      | none => acc
  let logicDecls := declsOf irisLogicPrefixes
  if logicDecls.isEmpty then
    IO.eprintln s!"[check-tcb] FAIL: no declaration of the Iris-based logic found under {irisLogicTops}"
    return 1
  let bad := (collectAxioms env logicDecls).toList.filter (!allowedAxioms.contains ·)
  unless bad.isEmpty do
    IO.eprintln s!"[check-tcb] FAIL: the Iris-based logic depends on non-standard axioms: {bad}"
    return 1
  IO.println s!"[check-tcb] OK: the Iris-based logic ({logicDecls.size} declarations) uses only standard axioms (no sorry)."
  for pfx in proofPrefixes do
    let decls := declsOf [pfx]
    if decls.isEmpty then
      IO.eprintln s!"[check-tcb] FAIL: no declaration found under `{pfx}`"
      return 1
    let bad := (collectAxioms env decls).toList.filter (!allowedAxioms.contains ·)
    unless bad.isEmpty do
      IO.eprintln s!"[check-tcb] FAIL: `{pfx}` depends on non-standard axioms: {bad}"
      return 1
    IO.println s!"[check-tcb] OK: `{pfx}` ({decls.size} declarations, proofs on the Iris-based logic) uses only standard axioms (no sorry)."
  return 0

private def countFileLines (path : System.FilePath) : IO Nat := do
  let content ← IO.FS.readFile path
  return (content.splitOn "\n").length

private def tcbFiles : List String :=
  [ "tcb/Core/Types.lean"
  , "tcb/Core/IR.lean"
  , "tcb/Core/Contract.lean"
  , "tcb/Core/Unit.lean"
  , "tcb/Semantics/Value.lean"
  , "tcb/Semantics/Mem.lean"
  , "tcb/Semantics/Ext.lean"
  , "tcb/Semantics/Eval.lean"
  , "tcb/Semantics/Step.lean"
  , "tcb/Spec/ContractSafety.lean"
  ]

private def maxTcbLines : Nat := 5000

private def compilerTcbFiles : List String :=
  [ "tcb/c2lean/mod.rs"
  , "tcb/c2lean/clang_ast.rs"
  , "tcb/c2lean/ctype.rs"
  , "tcb/c2lean/emit_core.rs"
  , "tcb/c2lean/emit_json.rs"
  , "tcb/c2lean/emit_lean.rs"
  , "tcb/c2lean/ir.rs"
  , "tcb/c2lean/json.rs"
  , "tcb/c2lean/layout.rs"
  , "tcb/c2lean/lower_expr.rs"
  , "tcb/c2lean/lower_init.rs"
  , "tcb/c2lean/lower_stmt.rs"
  , "tcb/c2lean/lower_tu.rs"
  ]

private def libcTcbFiles : List String :=
  [ "tcb/Libc.lean"
  , "tcb/Libc/Alloc.lean"
  , "tcb/Libc/AllocExt.lean"
  , "tcb/Libc/Builtins.lean"
  , "tcb/Libc/Common.lean"
  , "tcb/Libc/MemStr.lean"
  , "tcb/Libc/PosixFd.lean"
  , "tcb/Libc/PosixFs.lean"
  , "tcb/Libc/PosixNet.lean"
  , "tcb/Libc/PosixSys.lean"
  ]

private def runCheckTcb (project : String) : IO UInt32 := do
  initSearchPath (← findSysroot)
  -- 1. Check Pure C11/C2y Kernel TCB line budget (≤ 5,000 LOC).
  let mut totalLines : Nat := 0
  for f in tcbFiles do
    let n ← countFileLines f
    totalLines := totalLines + n
  IO.println s!"[check-tcb] Trusted kernel LOC (Core + Semantics + Spec): {totalLines} / {maxTcbLines}"
  if totalLines > maxTcbLines then
    IO.eprintln s!"[check-tcb] FAIL: TCB line count {totalLines} exceeds budget {maxTcbLines}"
    return 1
  -- 2. Audit explicit Compiler TCB (`tcb/c2lean/*.rs`) and Libc TCB (`tcb/Libc*.lean`).
  let mut compilerLines : Nat := 0
  for f in compilerTcbFiles do
    let n ← countFileLines f
    compilerLines := compilerLines + n
  let mut libcLines : Nat := 0
  for f in libcTcbFiles do
    let n ← countFileLines f
    libcLines := libcLines + n
  IO.println s!"[check-tcb] Trusted compiler LOC (tcb/c2lean/*.rs, {compilerTcbFiles.length} files): {compilerLines}"
  IO.println s!"[check-tcb] Trusted Libc LOC (tcb/Libc*.lean, {libcTcbFiles.length} files): {libcLines}"
  -- 3. Check final theorem axioms for `<Project>.Contract` (`<Project>.safety`).
  let rootMod := Name.mkStr (Name.mkSimple project) "Contract"
  let thmName := Name.mkStr (Name.mkSimple project) "safety"
  checkTheoremAxioms rootMod thmName

/-- Two units complete `struct S` differently and each reads its own member; a third declares the
first one's `S` again. `linkTUArray` keeps the second unit's record apart and shares the third's. -/
private def linkLocalRecordsLitmus : Tests.SemanticsLitmus.LitmusCase :=
  let i32 : Core.CTy := .int .i32
  let getter (tuId name fld : String) (v : Int) (rec_ : Core.RecordLayout) : Core.TranslationUnit :=
    let s : Core.Expr := .addrOfLocal "s" (.structTy "S")
    { tuId := tuId, cFile := tuId, tags := [rec_]
      fns := [{ sym := ⟨none, name⟩, retTy := i32, params := [], locals := [⟨"s", .structTy "S", true⟩, ⟨"r", i32, false⟩]
                body := .seq (.store (.fieldAddr s "S" fld) i32 (.intLit .i32 v))
                  (.seq (.load "r" (.fieldAddr s "S" fld) i32) (.returnStmt (some (.var "r" i32)))) }] }
  let small : Core.RecordLayout := { tag := "S", isUnion := false, size := 4, align := 4, fields := [⟨"x", 0, i32, none⟩] }
  let wide : Core.RecordLayout :=
    { tag := "S", isUnion := false, size := 16, align := 8, fields := [⟨"pad", 0, .int .i64, none⟩, ⟨"y", 8, i32, none⟩] }
  let call (dst fn : String) : Core.Stmt := .call (some dst) (.addrOfFn ⟨none, fn⟩ i32 [] false) []
  let mainTu : Core.TranslationUnit :=
    { tuId := "m.c", cFile := "m.c"
      fns := [{ sym := ⟨none, "main"⟩, retTy := i32, params := []
                locals := [⟨"a", i32, false⟩, ⟨"b", i32, false⟩, ⟨"c", i32, false⟩]
                body := .seq (call "a" "get_a") (.seq (call "b" "get_b") (.seq (call "c" "get_c")
                  (.returnStmt (some (.binary .add (.binary .add (.var "a" i32) (.var "b" i32) i32) (.var "c" i32) i32))))) }] }
  let prog := CoreLoader.Macro.linkTUArray
    #[mainTu, getter "a.c" "get_a" "x" 5 small, getter "b.c" "get_b" "y" 7 wide, getter "c.c" "get_c" "x" 30 small]
  let res := Tests.Run.runProgram 500 prog ⟨none, "main"⟩ []
  { name := "Link_same_tag_different_records_stay_local"
    passed := res == .ok (.int .i32 (BitVec.ofInt 32 42)) && prog.tags.size == 2
    detail := s!"res = {repr res}, tags = {prog.tags.keys}" }

/-- Two units are both called `x.c` and each defines a `static` object `n` and a `static` function
`bump` of its own (C17 6.2.2p3: different entities). `linkTUArray` keeps them apart: each
unit's external function reaches its own `bump`, and each `bump` its own `n`. -/
private def linkLocalStaticsLitmus : Tests.SemanticsLitmus.LitmusCase :=
  let i32 : Core.CTy := .int .i32
  let n : Core.SymRef := ⟨some "x.c", "n"⟩
  let bump : Core.SymRef := ⟨some "x.c", "bump"⟩
  let unit (dir name : String) (v k : Int) : Core.TranslationUnit :=
    { tuId := "x.c", cFile := s!"{dir}/x.c"
      globals := [{ sym := n, ty := i32, isConst := false, init? := some (.expr (.intLit .i32 v)) }]
      fns := [
        { sym := bump, retTy := i32, params := [], locals := [⟨"r", i32, false⟩]
          body := .seq (.load "r" (.addrOfGlobal n i32) i32)
            (.seq (.setLocal "r" (.binary .add (.var "r" i32) (.intLit .i32 k) i32))
              (.seq (.store (.addrOfGlobal n i32) i32 (.var "r" i32)) (.returnStmt (some (.var "r" i32))))) },
        { sym := ⟨none, name⟩, retTy := i32, params := [], locals := [⟨"r", i32, false⟩]
          body := .seq (.call (some "r") (.addrOfFn bump i32 [] false) []) (.returnStmt (some (.var "r" i32))) }] }
  let call (dst fn : String) : Core.Stmt := .call (some dst) (.addrOfFn ⟨none, fn⟩ i32 [] false) []
  let mainTu : Core.TranslationUnit :=
    { tuId := "m.c", cFile := "m.c"
      fns := [{ sym := ⟨none, "main"⟩, retTy := i32, params := []
                locals := [⟨"a", i32, false⟩, ⟨"b", i32, false⟩, ⟨"c", i32, false⟩]
                body := .seq (call "a" "bump_a") (.seq (call "b" "bump_b") (.seq (call "c" "bump_a")
                  (.returnStmt (some (.binary .add (.binary .add (.var "a" i32) (.var "b" i32) i32) (.var "c" i32) i32))))) }] }
  let prog := CoreLoader.Macro.linkTUArray #[mainTu, unit "a" "bump_a" 5 1, unit "b" "bump_b" 20 9]
  let res := Tests.Run.runProgram 500 prog ⟨none, "main"⟩ []
  { name := "Link_same_file_name_statics_stay_local"
    passed := res == .ok (.int .i32 (BitVec.ofInt 32 42)) && prog.fns.length == 5 && prog.globals.length == 2
    detail := s!"res = {repr res}, fns = {prog.fns.map (·.sym.tu?)}, globals = {prog.globals.map (·.sym.tu?)}" }

private def runTestSem : IO UInt32 := do
  let cases := Tests.SemanticsLitmus.runLitmusSuite ++ [linkLocalRecordsLitmus, linkLocalStaticsLitmus]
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

/-- Parse simple canonical C type names used in `constAsserts` (`sizeof(...)`/`alignof(...)`). -/
private def parseAssertTy? (tags : Core.TypeEnv) (raw : String) : Option Core.CTy :=
  let s := raw.trimAscii.toString
  if s.endsWith "*" then some (.ptr .void)
  else match s with
  | "_Bool" | "bool" => some .bool
  | "char" | "signed char" => some (.int .i8)
  | "unsigned char" => some (.int .u8)
  | "short" | "signed short" | "short int" => some (.int .i16)
  | "unsigned short" | "unsigned short int" => some (.int .u16)
  | "int" | "signed" | "signed int" => some (.int .i32)
  | "unsigned" | "unsigned int" => some (.int .u32)
  | "long" | "long int" | "long long" | "long long int" => some (.int .i64)
  | "unsigned long" | "unsigned long int" | "unsigned long long" | "unsigned long long int" => some (.int .u64)
  | "__int128" | "signed __int128" | "__int128_t" => some (.int .i128)
  | "unsigned __int128" | "__uint128_t" => some (.int .u128)
  | "float" => some (.flt .f32)
  | "double" => some (.flt .f64)
  | _ =>
    if s.startsWith "struct " then
      let tag := (s.drop 7).trimAscii.toString
      if tags.contains tag then some (.structTy tag) else none
    else if s.startsWith "union " then
      let tag := (s.drop 6).trimAscii.toString
      if tags.contains tag then some (.unionTy tag) else none
    else none

/-- Verify internal record-layout consistency and `constAsserts` against Lean's `sizeofTy`/`alignofTy`/`fieldLayout?`. -/
private def checkTuConstAsserts (tu : Core.TranslationUnit) : List String := Id.run do
  let tags := (Core.linkTUs [tu]).tags
  let mut errs : List String := []
  for r in tu.tags do
    if r.align == 0 then
      errs := errs ++ [s!"record `{r.tag}` has align = 0"]
    else if r.size % r.align != 0 then
      errs := errs ++ [s!"record `{r.tag}` size {r.size} not multiple of align {r.align}"]
    for fl in r.fields do
      if fl.bitOffset?.isNone then
        let fsz := Core.sizeofTy tags fl.ty
        if fl.offset + fsz > r.size then
          errs := errs ++ [s!"field `{r.tag}.{fl.name}` [{fl.offset}, {fl.offset + fsz}) exceeds record size {r.size}"]
  for (k, exp) in tu.constAsserts do
    if k.startsWith "sizeof(" && k.endsWith ")" then
      let inner := ((k.drop 7).dropEnd 1).toString
      if let some ty := parseAssertTy? tags inner then
        let got : Int := Core.sizeofTy tags ty
        if got != exp then
          errs := errs ++ [s!"constAssert `{k}`: expected {exp}, Lean sizeofTy = {got}"]
    else if k.startsWith "alignof(" && k.endsWith ")" then
      let inner := ((k.drop 8).dropEnd 1).toString
      if let some ty := parseAssertTy? tags inner then
        let got : Int := Core.alignofTy tags ty
        if got != exp then
          errs := errs ++ [s!"constAssert `{k}`: expected {exp}, Lean alignofTy = {got}"]
    else if k.startsWith "__builtin_offsetof(" && k.endsWith ")" then
      let inner := ((k.drop 19).dropEnd 1).toString
      match inner.splitOn "," with
      | [tyPart, fldPart] =>
        let fld := fldPart.trimAscii.toString
        if !(fld.contains '.') then
          if let some (.structTy tag) := parseAssertTy? tags tyPart then
            if let some fl := Core.fieldLayout? tags tag fld then
              if (fl.offset : Int) != exp then
                errs := errs ++ [s!"constAssert `{k}`: expected {exp}, Lean fieldLayout? = {fl.offset}"]
          else if let some (.unionTy tag) := parseAssertTy? tags tyPart then
            if let some fl := Core.fieldLayout? tags tag fld then
              if (fl.offset : Int) != exp then
                errs := errs ++ [s!"constAssert `{k}`: expected {exp}, Lean fieldLayout? = {fl.offset}"]
      | _ => pure ()
  return errs

/-- `a` followed by `b` as one archive, as `ld a.a b.a` searches them: a symbol `a` defines is
taken from `a`, and `b` is searched for the others only. -/
private def appendArchive (a b : CoreLoader.Macro.LibArchive) : CoreLoader.Macro.LibArchive :=
  let off := a.tus.size
  { tus := a.tus ++ b.tus
    symToTus := b.symToTus.foldl (init := a.symToTus) fun acc sym idxs =>
      if acc.contains sym then acc else acc.insert sym (idxs.map (· + off))
    tuRefs := a.tuRefs ++ b.tuRefs }

/-- Load the archives `mods` as one, searched in the order given (`appendArchive`). The units
of an archive module `M` are the `*.tu` constants under the prefix `M`. -/
private def loadArchives (mods : List String) : IO (Except String CoreLoader.Macro.LibArchive) := do
  let mut acc := CoreLoader.Macro.LibArchive.empty
  for m in mods do
    match ← CoreLoader.Macro.loadLibArchive m.toName m with
    | .ok a => acc := appendArchive acc a
    | .error err => return .error s!"archive `{m}`: {err}"
  return .ok acc

/-- The libc of a program translated against the host's glibc headers (`tests/`, the
differential corpus): the glibc ABI bridge `Musl.Glibc` in front of the compiled musl. -/
private def glibcHostArchives : List String := ["Musl.Glibc", "Musl.All"]

/-- Compile and execute one C file with Clang ASan/UBSan (+ `-O2` for non-UB) and compare against `Tests.Run`. -/
private def runOneDiff (ccCmd : String) (workDir : System.FilePath)
    (tagPrefix name : String) (cPath : System.FilePath) (tu : Core.TranslationUnit)
    (muslArch : CoreLoader.Macro.LibArchive)
    (expectUB : Bool) (expectedExit? : Option Int := none)
    (expectedUBSubstr? : Option String := none) : IO Bool := do
  let caErrs := checkTuConstAsserts tu
  if !caErrs.isEmpty then
    IO.eprintln s!"[diff-test] [FAIL] {tagPrefix}/{name}: constAsserts/layout mismatch: {caErrs}"
    return false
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
  let prog := muslArch.linkWithTUs #[tu]
  let semRes := Tests.Run.runProgram 200000 prog ⟨none, "main"⟩ []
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
over forward `tests/*.c -> c2lean --core` cases. -/
private def runDiffTest : IO UInt32 := do
  let workDir : System.FilePath := "build/diff-test"
  IO.FS.createDirAll workDir
  let muslArch ← match ← loadArchives glibcHostArchives with
    | .ok a => pure a
    | .error err =>
      IO.eprintln s!"[diff-test] FAIL: failed to load the libc archives: {err}"
      return 1
  let ccCmd ← if (← System.FilePath.pathExists "/usr/bin/clang") then pure "/usr/bin/clang" else pure "clang"
  let mut failed : Nat := 0
  let mut total : Nat := 0
  for fc in Tests.SemDiff.allCases do
    total := total + 1
    match ← CoreLoader.Macro.loadTuFromOLean `Tests.SemDiff "Tests.SemDiff" fc.tuDecl with
    | .error err =>
      IO.eprintln s!"[diff-test] [FAIL] c2lean/{fc.name}: failed to load .olean TU `{fc.tuDecl}`: {err}"
      failed := failed + 1
    | .ok tu =>
      if !(← runOneDiff ccCmd workDir "c2lean" fc.name fc.cFile tu muslArch fc.expectUB fc.expectedExit? fc.expectedUBSubstr?) then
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
    match ← CoreLoader.Json.loadTUFile jsonPath, ← CoreLoader.Macro.loadTuFromOLean `Tests.SemDiff "Tests.SemDiff" fc.tuDecl with
    | .error err, _ =>
      IO.eprintln s!"[check-json-eq] JSON parse error: {err}"
      return 1
    | _, .error err =>
      IO.eprintln s!"[check-json-eq] .olean decode error: {err}"
      return 1
    | .ok jtu, .ok ltu =>
      if jtu == ltu then
        IO.println s!"[check-json-eq] OK: JSON TU == Kernel .olean TU ({semDiffName}, {jtu.fns.length} fns)"
        return 0
      else
        IO.eprintln s!"[check-json-eq] FAIL: JSON TU != Kernel .olean TU ({semDiffName})"
        return 1

/-- Batch-evaluate standalone Core-IR JSON translation units (Cerberus, GCC-torture, TCC, …) with
`Tests.Run`, i.e. on the trusted `Semantics.step`, in a single Lean process, emitting JSON lines. -/
private def runEvalJsonBatch (batchPath : String) : IO UInt32 := do
  let muslArch ← match ← loadArchives glibcHostArchives with
    | .ok a => pure a
    | .error err =>
      IO.eprintln s!"[eval-json-batch] failed to load the libc archives: {err}"
      return 1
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
      match ← CoreLoader.Json.loadTUFile jpath with
      | .error err =>
        let out := Json.mkObj [("name", Json.str name), ("loadError", Json.str err)]
        IO.println out.compress
      | .ok tu =>
        let caErrs := checkTuConstAsserts tu
        if !caErrs.isEmpty then
          let out := Json.mkObj [("name", Json.str name), ("loadError", Json.str s!"constAsserts mismatch: {caErrs}")]
          IO.println out.compress
          continue
        let tr := Tests.Run.runProgramFull fuel (muslArch.linkWithTUs #[tu]) ⟨none, "main"⟩ []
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

/-- Run the axiom audit of the Iris-based logic in a fresh child process, like
`runCheckTcbIsolated`. -/
private def runCheckLogicAxiomsIsolated (projects : List String) : IO UInt32 := do
  let self ← IO.appPath
  let child ← IO.Process.spawn {
    cmd := self.toString
    args := ("_logic" :: projects).toArray
  }
  child.wait

/-- Build `oss-proof` (release) and run unified external differential tests (`lake test -- diff`). -/
private def runExternalDiff (extraArgs : List String) : IO UInt32 := do
  let cargo ← findCargoCmd
  let b ← IO.Process.spawn {
    cmd := cargo
    args := #["build", "--release", "-j", "2", "--manifest-path", "tools/Cargo.toml"]
    env := #[("RUSTFLAGS", some "-D warnings")]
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
    args := #["build", "--release", "-j", "2", "--manifest-path", "tools/Cargo.toml"]
    env := #[("RUSTFLAGS", some "-D warnings")]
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
private def loadProgramFromIrPath (irPath : System.FilePath)
    (archive : CoreLoader.Macro.LibArchive := CoreLoader.Macro.LibArchive.empty) :
    IO (Except String Core.Program) := do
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
  let mut progTUs : Array Core.TranslationUnit := #[]
  for jp in jsonPaths do
    match ← CoreLoader.Json.loadTUFile jp.toString with
    | .error err => return .error s!"failed to load `{jp}`: {err}"
    | .ok tu => progTUs := progTUs.push tu
  let resolvedTUs := archive.resolveForTUs progTUs
  let prog := CoreLoader.Macro.linkTUArray resolvedTUs
  let muslCount := resolvedTUs.size - progTUs.size
  IO.eprintln s!"[run-curl-worker] Loaded {progTUs.size} + {muslCount} archive TUs ({prog.fns.length} fns, {prog.globals.length} globals)"
  return .ok prog

/-- Persistent `Semantics.step` worker loop serving `oss-proof diff-curl` / `oss-proof run-curl`.
Supports `--module <Lean.Module>` (loads kernel-verified `.olean` TUs directly from `Projects/*/Code/`
so execution and proof share the exact same Lean kernel definitions) or `--ir <path>` for JSON dirs.
The program is linked like `cc prog.o -lA -lB -lc`: every `--lib <Lean.Module>` is an archive of
compiled units searched on demand in the order given, and `Musl.All` comes last. curl-core takes
`--lib Mbedtls.All --lib Zlib.All --lib Libpsl.All`; a program translated against glibc headers
takes `--lib Musl.Glibc`. -/
private def runCurlWorker (args : List String) : IO UInt32 := do
  let rec parseOpts (ir? mod? pfx? : Option String) (libs : List String) (maxStack : Nat) :
      List String → Except String (Option String × Option String × Option String × List String × Nat)
    | [] =>
      if mod?.isSome || ir?.isSome then .ok (ir?, mod?, pfx?, libs, maxStack)
      else .error "missing required --module <Lean.Module> or --ir <path>"
    | "--ir" :: p :: rest => parseOpts (some p) mod? pfx? libs maxStack rest
    | "--module" :: m :: rest => parseOpts ir? (some m) pfx? libs maxStack rest
    | "--code-prefix" :: p :: rest => parseOpts ir? mod? (some p) libs maxStack rest
    | "--lib" :: m :: rest => parseOpts ir? mod? pfx? (libs ++ [m]) maxStack rest
    | "--max-stack" :: n :: rest =>
      match n.toNat? with
      | some v => parseOpts ir? mod? pfx? libs v rest
      | none => .error s!"invalid --max-stack: {n}"
    | other :: _ => .error s!"unknown option: {other}"
  match parseOpts none none none [] 256 args with
  | .error err =>
    IO.eprintln s!"[run-curl-worker] {err}"
    return 2
  | .ok (ir?, mod?, pfx?, libs, maxStack) =>
    let muslArch ← match ← loadArchives (libs ++ ["Musl.All"]) with
      | .ok a => pure a
      | .error err =>
        IO.eprintln s!"[run-curl-worker] failed to load the library archives: {err}"
        return 1
    let progRes ← match mod?, ir? with
      | some modStr, _ =>
        let modName := modStr.toName
        let codePfx := pfx?.getD (
          match modStr.splitOn "." with
          | p :: c :: _ => s!"{p}.{c}"
          | _ => modStr)
        CoreLoader.Macro.loadProgramFromModule modName codePfx muslArch
      | none, some irStr => loadProgramFromIrPath irStr muslArch
      | none, none => pure (.error "no source specified")
    match progRes with
    | .error err =>
      IO.eprintln s!"[run-curl-worker] {err}"
      return 1
    | .ok prog =>
      match Tests.IoOracle.prepareProgram prog ⟨none, "main"⟩ maxStack with
      | .error err =>
        IO.eprintln s!"[run-curl-worker] prepareProgram failed: {err}"
        return 1
      | .ok pp =>
        Tests.IoOracle.runWorkerLoop pp ((← IO.getEnv "CPROOF_UB_TRACE").isSome)

/-- Concise human-readable verification dashboard (`lake exe cproof status`). -/
private def runStatus : IO UInt32 := do
  IO.println "=== oss-proof (`c-proof`) Verification Status ==="
  IO.println "Contract     : proof/Curl/Contract.lean (Curl.safety)"
  IO.println "Non-vacuity  : proof/Curl/NonVacuity.lean (Curl.NonVacuity.safety_nonvacuous)"
  IO.println "Proved (Iris): 22 TUs / 146 functions (18 curl: tool_main, tool_stderr, timediff, strcopy, dynbuf, warnless, strdup, bufref, strcase, llist, nonblock, wait, strequal, slist, strparse, timeval, splay, hash + 4 musl: explicit_bzero, gettimeofday, __secs_to_tm, gmtime_r)"
  IO.println "Assumed deps : 4 unlinked main callees (errorf, globalconf_init, operate, globalconf_free)"
  if (← runCheckTcbIsolated "Curl") != 0 then return 1
  runCheckLogicAxiomsIsolated ["Curl"]

/-- Unified verification gate (`lake test` / `lake exe cproof check [Project...]`).
Runs Rust unit tests (`-D warnings`), opaque-barrier audit, operational UB Litmus suite,
4 checked-in Lean-vs-Clang + JSON roundtrip fixtures, all `tests/*.c` tests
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
  if (← runCheckLogicAxiomsIsolated projects) != 0 then return 1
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
  | ["status"] => Tool.runStatus
  | ["_tcb", project] => Tool.runCheckTcb project
  | "_logic" :: projects => Tool.runCheckLogicAxioms projects
  | ["check-json-eq", jsonPath, name] => Tool.runCheckJsonEq jsonPath name
  | ["eval-json-batch", batchPath] => Tool.runEvalJsonBatch batchPath
  | _ =>
    IO.eprintln "Usage: cproof <status | check [--projects P1,P2] [Project...] | diff [opts...] | check-json-eq <json> <name> | eval-json-batch <batch.json>>"
    return 2

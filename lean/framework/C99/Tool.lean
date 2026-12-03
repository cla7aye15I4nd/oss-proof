import Lean
import C99
import C99.Contract
import C99.CallSignature

/-!
# Project Tooling (`C99.Tool`)

What a project's command-line tool is assembled from: writing the C printed from a list of
translation units, generating `_Static_assert` layout checks, comparing contracts and exported
symbols with a public API, and the trusted-base audit (size budgets, no `sorry` or `axiom` in the
sources, only the standard axioms reachable from the proof). Nothing here is trusted by a proof.
-/

namespace C99.Tool

open Machine

open C99 Machine

/-! ## 1. C emission and `_Static_assert` layout checks -/

/-- Write every translation unit (headers and C files) into `dir`, at its upstream path
(`src/lookup.c` goes to `dir/src/lookup.c`). -/
def emit (files : List TU) (dir : System.FilePath) : IO Unit := do
  IO.FS.createDirAll dir
  for tu in files do
    let path := dir / tu.fileName
    if let some parent := path.parent then IO.FS.createDirAll parent
    IO.FS.writeFile path (EmitC.emitTU tu)

/-- A struct whose size and field offsets are asserted: its tag in the Lean program, and how the
reference headers (`refCTy`) and the emitted headers (`leanCTy`) spell its type. -/
structure AbiStruct where
  tag : String
  refCTy : String
  leanCTy : String

/-- One generated C file of assertions: against the reference headers or the emitted ones. -/
structure AbiCheckUnit where
  fileName : String
  includes : List String
  structs : List AbiStruct
  useLeanTy : Bool

private def genStructAsserts (tags : TypeEnv) (spec : AbiStruct) (useLeanTy : Bool) :
    Except String (Nat × List String) := do
  let cty := if useLeanTy then spec.leanCTy else spec.refCTy
  let flds ← match tags.lookup spec.tag with
    | some (.structDef fs _) => pure fs
    | _ => throw s!"missing struct tag `{spec.tag}` in the program's type environment"
  let sz := sizeofTy tags (.structTy spec.tag)
  let mut lines := [s!"_Static_assert(sizeof({cty}) == {sz}, \"sizeof mismatch: {spec.tag}\");"]
  for (fname, _) in flds do
    let some (foff, fty) := fieldLayout? tags (.structTy spec.tag) fname
      | throw s!"missing layout for `{spec.tag}.{fname}`"
    let fsz := sizeofTy tags fty
    lines := lines ++ [
      s!"_Static_assert(offsetof({cty}, {fname}) == {foff}, \"offsetof mismatch: {spec.tag}.{fname}\");",
      s!"_Static_assert(sizeof((({cty} *)0)->{fname}) == {fsz}, \"field sizeof mismatch: {spec.tag}.{fname}\");"
    ]
  return (flds.length, lines)

private def renderCheckUnit (tags : TypeEnv) (includes : List String)
    (specs : List AbiStruct) (useLeanTy : Bool) : Except String (Nat × String) := do
  let mut lines := includes ++ [""]
  let mut totalFields := 0
  for spec in specs do
    let (nf, ls) ← genStructAsserts tags spec useLeanTy
    totalFields := totalFields + nf
    lines := lines ++ ls
  return (totalFields, String.intercalate "\n" lines ++ "\n")

/-- Write the assertion files; returns the number of fields asserted against the emitted headers. -/
def emitAbiChecks (tags : TypeEnv) (units : List AbiCheckUnit) (dir : System.FilePath) :
    IO (Except String Nat) := do
  IO.FS.createDirAll dir
  let mut leanFields := 0
  for u in units do
    match renderCheckUnit tags u.includes u.structs u.useLeanTy with
    | .error err => return .error err
    | .ok (nf, text) =>
      if u.useLeanTy then leanFields := leanFields + nf
      IO.FS.writeFile (dir / u.fileName) text
  return .ok leanFields

/-! ## 2. Public API coverage -/

private partial def tyCanon : CTy → CTy
  | .const_ t => .const_ (tyCanon t)
  | .ptr t => .ptr (tyCanon t)
  | .array t n => .array (tyCanon t) n
  | .fnPtr r ps v => .fnPtr (tyCanon r) (ps.map tyCanon) v
  | .aligned n t => .aligned n (tyCanon t)
  | .atomic t => .atomic (tyCanon t)
  | .vector t n => .vector (tyCanon t) n
  | .typedef _ t => tyCanon t
  | t => t

def isIdentStart (c : Char) : Bool := c.isAlpha || c == '_'
def isIdentChar (c : Char) : Bool := isIdentStart c || c.isDigit
def isCWhitespace (c : Char) : Bool := c == ' ' || c == '\t' || c == '\n' || c == '\r'

def stripCComments (src : String) : String := Id.run do
  let cs := src.toList.toArray
  let n := cs.size
  let mut out : Array Char := Array.mkEmpty n
  let mut i := 0
  let mut inBlock := false
  while i < n do
    let c := cs[i]!
    let nxt := if i + 1 < n then cs[i + 1]! else '\x00'
    if inBlock then
      if c == '*' && nxt == '/' then
        inBlock := false
        out := out.push ' ' |>.push ' '
        i := i + 2
      else
        out := out.push (if c == '\n' then '\n' else ' ')
        i := i + 1
    else if c == '/' && nxt == '*' then
      inBlock := true
      out := out.push ' ' |>.push ' '
      i := i + 2
    else
      out := out.push c
      i := i + 1
  return String.ofList out.toList

def matchWordAt (cs : Array Char) (pos : Nat) (word : String) : Bool := Id.run do
  let wcs := word.toList.toArray
  if pos + wcs.size > cs.size then return false
  if pos > 0 && isIdentChar cs[pos - 1]! then return false
  for j in [:wcs.size] do
    if cs[pos + j]! != wcs[j]! then return false
  if pos + wcs.size < cs.size && isIdentChar cs[pos + wcs.size]! then return false
  return true

def uniqueSorted (xs : List String) : List String :=
  (xs.toArray.qsort (· < ·)).toList.eraseDups

private def findDuplicates (xs : List String) : List String := Id.run do
  let sorted := (xs.toArray.qsort (· < ·)).toList
  let mut dups : List String := []
  let mut prev? : Option String := none
  for x in sorted do
    if prev? == some x && !dups.contains x then
      dups := dups ++ [x]
    prev? := some x
  return dups

/-- The public surface a library is checked against: the documented functions, each of which must
carry exactly one contract, and every symbol the library must export. -/
structure ApiSurface where
  documented : List String
  exports : List String

/-- Type-check each exported definition against a declaration in the independently supplied header.
Expand DSL typedefs before printing so a changed typedef in the header cannot change both types. -/
private def checkHeaderSignatures (path : System.FilePath) (flags : Array String)
    (exports : List FnDef) : IO Bool := do
  let assertions := exports.map fun f =>
    let ty := tyCanon (.fnPtr f.retTy (f.params.map (·.ty)) f.variadic)
    let expected := EmitC.emitDecl "" ty
    s!"_Static_assert(__builtin_types_compatible_p(__typeof__(&{f.name}), {expected}), \"{f.name} signature mismatch\");"
  let result ← IO.Process.output {
    cmd := "cc", args := #["-std=gnu17", "-Werror=strict-prototypes"] ++ flags ++
      #["-include", path.toString, "-x", "c", "-fsyntax-only", "-"] } (String.intercalate "\n" assertions)
  if result.exitCode != 0 then IO.eprint result.stderr
  return result.exitCode == 0

/-- Check contract and export coverage, signatures of program prototypes and definitions, and
optionally all exported function types in an independent public header. -/
def checkApi {View : Type} (prog : Prog) (tus : List TU) (contracts : List (FnContract View))
    (api : ApiSurface) (header? : Option System.FilePath := none)
    (headerFlags : Array String := #[]) : IO UInt32 := do
  let docApis := uniqueSorted api.documented
  let expectedExports := uniqueSorted api.exports
  let cNames := contracts.map (·.fnName)
  let mismatches := contracts.filterMap fun c =>
    match prog.fns c.fnName, prog.fnProtos c.fnName with
    | some f, some (rt, ps, v) =>
      let contractTy := tyCanon (.fnPtr c.retTy c.paramTys c.variadic)
      if tyCanon (.fnPtr rt ps v) == contractTy &&
          tyCanon (.fnPtr f.retTy (f.params.map (·.ty)) f.variadic) == contractTy
      then none else some c.fnName
    | _, _ => some c.fnName
  let functions := (tus.flatMap TU.items).filterMap fun
    | .fnDef f => some f | _ => none
  let exportedFns := functions.filter (·.linkage == Linkage.export_)
  let exports := exportedFns.map (·.name)
  let definitions := uniqueSorted (functions.map (·.name))
  let badDefinitions := definitions.filter (!Sem.internalPrototypeOK prog ·)
  if !badDefinitions.isEmpty then
    IO.eprintln s!"Resolved prototypes incompatible with internal definitions: {badDefinitions}"
    return 1
  let dupContracts := findDuplicates cNames
  let dupExports := findDuplicates exports
  if !dupContracts.isEmpty then
    IO.eprintln s!"Duplicate contracts: {dupContracts}"
    return 1
  if !dupExports.isEmpty then
    IO.eprintln s!"Duplicate exported symbols: {dupExports}"
    return 1
  let contractSet := uniqueSorted cNames
  let exportSet := uniqueSorted exports
  let missingContracts := docApis.filter (!contractSet.contains ·)
  let extraContracts := contractSet.filter (!docApis.contains ·)
  if !missingContracts.isEmpty || !extraContracts.isEmpty then
    IO.eprintln s!"Contract/API mismatch: missing={missingContracts}, extra={extraContracts}"
    return 1
  if !mismatches.isEmpty then
    IO.eprintln s!"Signature mismatches between contracts and program: {mismatches}"
    return 1
  let missingExports := expectedExports.filter (!exportSet.contains ·)
  let extraExports := exportSet.filter (!expectedExports.contains ·)
  if !missingExports.isEmpty || !extraExports.isEmpty then
    IO.eprintln s!"Export/API mismatch: missing={missingExports}, extra={extraExports}"
    return 1
  if let some path := header? then
    unless ← checkHeaderSignatures path headerFlags exportedFns do return 1
  IO.println s!"Public API coverage OK: {contractSet.length}/{docApis.length} contracts; {exportSet.length}/{expectedExports.length} exports; {definitions.length} internal prototypes match their definitions."
  return 0

/-! ## 3. Trusted-base audit -/

/-- The framework files every proof trusts, relative to the framework source directory. -/
def modelFiles : List String :=
  ["Machine/Int.lean", "Machine/Mem.lean", "Machine/Libc.lean", "Machine.lean",
   "C99/BitField.lean", "C99/AST.lean", "C99/Semantics.lean", "C99/CallSignature.lean", "C99/Threads.lean", "C99/EmitC.lean", "C99.lean"]
/-- The contract record and the shared contract vocabulary. -/
def vocabularyFiles : List String := ["C99/Contract.lean", "C99/Spec.lean"]
def maxModelLoc : Nat := 3000
def maxVocabularyLoc : Nat := 160
def allowedAxioms : List Lean.Name := [``propext, ``Classical.choice, ``Quot.sound]

/-- What the audit needs to know about one project. Paths are relative to the working directory. -/
structure Audit where
  /-- Display name, e.g. `"zlib"`. -/
  name : String
  /-- Root of the project's module names, e.g. `` `Zlib ``. -/
  root : Lean.Name
  /-- The module whose import closure is the whole proof, e.g. `` `Zlib.Proof ``; `none` while the
  project has no proof (then the audit covers code and statement only, and fails at the end). -/
  proofRoot : Option Lean.Name
  /-- The statement that is proved, e.g. `` `Zlib.Spec.Goal.libz_safety ``; `none` with no proof. -/
  goal : Option Lean.Name
  /-- The theorem that proves it, e.g. `` `Zlib.Proof.LibzAsm.libz_safety ``; its type must be the
  goal. This is what the independent checker is pointed at. -/
  proof : Option Lean.Name := none
  /-- The project's sources: a directory and its umbrella file. -/
  projectDir : String
  /-- Files a reader must trust to know what was proved, and their size limit. -/
  statementFiles : List String
  /-- The modules of those files. Their imports must reach no proof engine and no proof. -/
  statementModules : List Lean.Name
  maxStatementLoc : Nat
  /-- The translated C code (for the size report). -/
  codeFiles : List String
  /-- Identifiers of this project that must not occur in the framework's trusted files. -/
  forbiddenTokens : List String
  frameworkDir : String := "lean/framework"
  extraSources : List String := []
  oleanPath : String := ".lake/build/lib/lean"

private def countLines (text : String) : Nat :=
  if text.isEmpty then 0
  else
    let lines := text.splitOn "\n"
    if text.endsWith "\n" then lines.length - 1 else lines.length

private def stripLean (stripStrings : Bool) (text : String) : String := Id.run do
  let cs := text.toList.toArray
  let n := cs.size
  let mut out : Array Char := Array.mkEmpty n
  let mut i := 0
  let mut blockDepth : Nat := 0
  let mut inLine := false
  let mut inStr := false
  let mut inChr := false
  while i < n do
    let ch := cs[i]!
    let nxt := if i + 1 < n then cs[i + 1]! else '\x00'
    if inLine then
      if ch == '\n' then
        inLine := false
        out := out.push '\n'
      else
        out := out.push ' '
      i := i + 1
    else if blockDepth > 0 then
      if ch == '/' && nxt == '-' then
        blockDepth := blockDepth + 1
        out := out.push ' ' |>.push ' '
        i := i + 2
      else if ch == '-' && nxt == '/' then
        blockDepth := blockDepth - 1
        out := out.push ' ' |>.push ' '
        i := i + 2
      else
        out := out.push (if ch == '\n' then '\n' else ' ')
        i := i + 1
    else if inStr then
      if stripStrings then
        if ch == '\\' && i + 1 < n then
          out := out.push ' ' |>.push ' '
          i := i + 2
        else if ch == '"' then
          inStr := false
          out := out.push ' '
          i := i + 1
        else
          out := out.push (if ch == '\n' then '\n' else ' ')
          i := i + 1
      else
        if ch == '\\' && i + 1 < n then
          out := out.push ch |>.push nxt
          i := i + 2
        else
          if ch == '"' then inStr := false
          out := out.push ch
          i := i + 1
    else if inChr then
      if ch == '\\' && i + 1 < n then
        out := out.push ' ' |>.push ' '
        i := i + 2
      else if ch == '\'' then
        inChr := false
        out := out.push ' '
        i := i + 1
      else
        out := out.push (if ch == '\n' then '\n' else ' ')
        i := i + 1
    else
      if ch == '-' && nxt == '-' then
        inLine := true
        out := out.push ' ' |>.push ' '
        i := i + 2
      else if ch == '/' && nxt == '-' then
        blockDepth := 1
        out := out.push ' ' |>.push ' '
        i := i + 2
      else if ch == '"' then
        inStr := true
        out := out.push (if stripStrings then ' ' else ch)
        i := i + 1
      else if stripStrings && ch == '\'' && i + 2 < n && (cs[i + 1]! == '\\' || cs[i + 2]! == '\'') then
        inChr := true
        out := out.push ' '
        i := i + 1
      else
        out := out.push ch
        i := i + 1
  return String.ofList out.toList

private def lineHasWord (line word : String) : Bool := Id.run do
  let cs := line.toList.toArray
  for i in [:cs.size] do
    if matchWordAt cs i word then return true
  return false

private def findWordsInText (text : String) (words : List String) : List (Nat × String) := Id.run do
  let mut hits : List (Nat × String) := []
  let mut idx := 1
  for line in text.splitOn "\n" do
    for w in words do
      if lineHasWord line w then
        hits := hits ++ [(idx, w)]
    idx := idx + 1
  return hits

private partial def collectLeanFiles (dir : System.FilePath) : IO (Array System.FilePath) := do
  let entries ← dir.readDir
  let mut acc : Array System.FilePath := #[]
  for e in entries do
    if (← e.path.isDir) then
      acc := acc ++ (← collectLeanFiles e.path)
    else if e.path.extension == some "lean" then
      acc := acc.push e.path
  return acc

private partial def transitiveImports (env : Lean.Environment) (roots : List Lean.Name) :
    Except String (List Lean.Name) := do
  let modNames := env.header.moduleNames
  let modData := env.header.moduleData
  let findIdx (m : Lean.Name) : Option Nat := Id.run do
    for i in [:modNames.size] do
      if modNames[i]! == m then return some i
    return none
  let mut queue := roots
  let mut visited : Lean.NameSet := {}
  while !queue.isEmpty do
    let m := queue.head!
    queue := queue.tail!
    if visited.contains m then continue
    visited := visited.insert m
    let some idx := findIdx m
      | throw s!"module `{m}` missing from loaded Lean environment"
    for imp in modData[idx]!.imports do
      if !visited.contains imp.module then
        queue := queue ++ [imp.module]
  return visited.toList

/-- Kernel-level part: the framework imports nothing of the project, and no axiom other than the
standard three is reachable from the goal or from any declaration of the framework or the project.
Without a proof, the statement modules are loaded instead of the proof root. -/
private def checkKernelEnv (a : Audit) (parts : Bool) : IO (Option String) := do
  Lean.initSearchPath (← Lean.findSysroot) [System.FilePath.mk a.oleanPath]
  let roots := match a.proofRoot with
    | some r => #[r]
    | none => if parts then a.statementModules.toArray.push (a.root ++ `Proof.Partial)
              else a.statementModules.toArray
  let env ← Lean.importModules (roots.map fun m => { module := m }) {}
  let modNames := env.header.moduleNames
  if let (some g, some t) := (a.goal, a.proof) then
    match env.find? t with
    | some (.thmInfo v) =>
      if !v.type.isConstOf g then
        return some s!"`{t}` does not state `{g}`"
    | _ => return some s!"`{t}` is not a theorem of `{roots}`"
  let isEngine (m : Lean.Name) := (`VCGen).isPrefixOf m || (`SepLogic).isPrefixOf m
  let isFramework (m : Lean.Name) :=
    (`Machine).isPrefixOf m || (`C99).isPrefixOf m || isEngine m
  let frameworkModules := modNames.toList.filter isFramework
  match transitiveImports env frameworkModules with
  | .error e => return some e
  | .ok deps =>
    let leaks := deps.filter (a.root.isPrefixOf ·)
    if !leaks.isEmpty then
      return some s!"framework modules transitively import {a.name} modules: {leaks}"
  -- The machine knows no language and no proof engine.
  match transitiveImports env (modNames.toList.filter ((`Machine).isPrefixOf ·)) with
  | .error e => return some e
  | .ok deps =>
    let leaks := deps.filter fun m => (`C99).isPrefixOf m || isEngine m
    if !leaks.isEmpty then
      return some s!"the Machine library imports language or engine modules: {leaks}"
  -- What a reader reads (code, contracts, statement) and what writes it (the surface language)
  -- must not depend on how it is proved.
  let isProof (m : Lean.Name) :=
    isEngine m || (`C99.Proof).isPrefixOf m || (a.root ++ `Proof).isPrefixOf m
  match transitiveImports env (a.statementModules ++ [`C99.DSL, `C99.Spec]) with
  | .error e => return some e
  | .ok deps =>
    let leaks := deps.filter isProof
    if !leaks.isEmpty then
      return some s!"{a.name}'s statement or the surface language imports proof modules: {leaks}"

  let mut targets : Array Lean.Name := a.goal.toArray
  for (cname, _) in env.constants do
    if let some idx := env.getModuleIdxFor? cname then
      let m := modNames[idx]!
      if isFramework m || a.root.isPrefixOf m then
        targets := targets.push cname

  -- One traversal with a shared visited set: every axiom reachable from any target. Same criterion as
  -- calling `collectAxioms` per target (each target's axioms ⊆ `allowedAxioms`), in linear time.
  let mut visited : Lean.NameSet := {}
  let mut stack : Array Lean.Name := targets
  let mut bad : Array Lean.Name := #[]
  while !stack.isEmpty do
    let c := stack.back!
    stack := stack.pop
    if visited.contains c then continue
    visited := visited.insert c
    let some ci := env.checked.get.find? c | continue
    let mut used : Array Lean.Name := ci.type.getUsedConstants
    match ci with
    | .axiomInfo _ => if !allowedAxioms.contains c then bad := bad.push c
    | .defnInfo v => used := used ++ v.value.getUsedConstants
    | .thmInfo v => used := used ++ v.value.getUsedConstants
    | .opaqueInfo v => used := used ++ v.value.getUsedConstants
    | .inductInfo v => used := used ++ v.ctors.toArray
    | _ => pure ()
    for u in used do
      if !visited.contains u then stack := stack.push u
  if !bad.isEmpty then
    return some s!"disallowed axioms reachable from `{roots}`: {bad.toList}"
  return none

private def countFiles (paths : List System.FilePath) : IO Nat :=
  paths.foldlM (fun acc p => do return acc + countLines (← IO.FS.readFile p)) 0

/-- The trusted-base audit of one project (`check-tcb`). -/
def checkTcb (a : Audit) (parts := false) : IO UInt32 := do
  if let some err ← checkKernelEnv a parts then
    IO.eprintln s!"Kernel check failed: {err}"
    return 1
  let fw : System.FilePath := ⟨a.frameworkDir⟩
  let inFw (f : String) : System.FilePath := fw / f
  let engineFiles := (← collectLeanFiles (fw / "VCGen")) ++ (← collectLeanFiles (fw / "SepLogic")) ++
    #[fw / "VCGen.lean", fw / "SepLogic.lean"]
  let frameworkFiles := (← collectLeanFiles (fw / "Machine")) ++ (← collectLeanFiles (fw / "C99")) ++
    engineFiles ++ #[fw / "Machine.lean", fw / "C99.lean"]
  let projectFiles := (← collectLeanFiles ⟨a.projectDir⟩).push ⟨a.projectDir ++ ".lean"⟩
  let all := (frameworkFiles ++ projectFiles ++ (a.extraSources.map System.FilePath.mk).toArray).qsort
    (·.toString < ·.toString)

  let mut sorryHits : List String := []
  let mut axiomHits : List String := []
  for p in all do
    let stripped := stripLean true (← IO.FS.readFile p)
    for (ln, w) in findWordsInText stripped ["sorry", "axiom"] do
      if w == "sorry" then sorryHits := sorryHits ++ [s!"{p}:{ln}"]
      else axiomHits := axiomHits ++ [s!"{p}:{ln}"]
  if !sorryHits.isEmpty then
    IO.eprintln s!"Found `sorry` in: {sorryHits}"
    return 1
  if !axiomHits.isEmpty then
    IO.eprintln s!"Found `axiom` in: {axiomHits}"
    return 1

  let trusted := (modelFiles ++ vocabularyFiles).map inFw
  let mut leaks : List String := []
  for p in trusted do
    let stripped := stripLean false (← IO.FS.readFile p)
    for (ln, tok) in findWordsInText stripped a.forbiddenTokens do
      leaks := leaks ++ [s!"{p}:{ln} ({tok})"]
  if !leaks.isEmpty then
    IO.eprintln s!"Found {a.name}-specific identifier in the framework's trusted files: {leaks}"
    return 1

  let modelLoc ← countFiles (modelFiles.map inFw)
  let vocabLoc ← countFiles (vocabularyFiles.map inFw)
  let statementLoc ← countFiles (a.statementFiles.map System.FilePath.mk)
  if modelLoc > maxModelLoc then
    IO.eprintln s!"Model LOC {modelLoc} exceeds budget {maxModelLoc}"
    return 1
  if vocabLoc > maxVocabularyLoc then
    IO.eprintln s!"Contract vocabulary LOC {vocabLoc} exceeds budget {maxVocabularyLoc}"
    return 1
  if statementLoc > a.maxStatementLoc then
    IO.eprintln s!"{a.name} statement LOC {statementLoc} exceeds budget {a.maxStatementLoc}"
    return 1

  let isUnder (dir : System.FilePath) (p : System.FilePath) := p.toString.startsWith (dir.toString ++ "/")
  let dslLoc ← countFiles (frameworkFiles.toList.filter fun p =>
    isUnder (fw / "C99" / "DSL") p && !trusted.contains p)
  let codeLoc ← countFiles (a.codeFiles.map System.FilePath.mk)
  let proofDir : System.FilePath := ⟨a.projectDir⟩ / "Proof"
  let proofLoc ← countFiles ((frameworkFiles.toList.filter fun p =>
      isUnder (fw / "C99" / "Proof") p || p == fw / "C99" / "Proof.lean" ||
      engineFiles.contains p) ++
    (projectFiles.toList.filter fun p => isUnder proofDir p || p == proofDir.withExtension "lean"))

  IO.println s!"Trusted-base audit ({a.name}):"
  IO.println s!"  Model (Machine: Int, Mem, Libc; C99: BitField, AST, Semantics, Threads, EmitC): {modelLoc} lines (limit {maxModelLoc})"
  IO.println s!"  Contract vocabulary (Contract, Spec): {vocabLoc} lines (limit {maxVocabularyLoc})"
  IO.println s!"  Statement ({", ".intercalate (a.statementFiles.map fun f => (System.FilePath.mk f).fileName.getD f)}): {statementLoc} lines (limit {a.maxStatementLoc})"
  IO.println s!"  C-like surface language (C99/DSL): {dslLoc} lines"
  IO.println s!"  {a.name} in the C-like language: {codeLoc} lines"
  if a.proofRoot.isSome || parts then
    IO.println s!"  Proofs (C99/Proof, VCGen, SepLogic, {a.projectDir}/Proof): {proofLoc} lines"
  else
    IO.println s!"  Proofs: none for {a.name} (C99/Proof, VCGen, SepLogic: {proofLoc} lines)"
  IO.println "  No sorry, no axiom, no project identifier in the trusted framework files; only the standard axioms are reachable."
  if a.proofRoot.isNone || a.goal.isNone || a.proof.isNone then
    if parts && a.proofRoot.isNone && a.goal.isNone && a.proof.isNone then
      IO.println s!"Partial proof audit passed for {a.root ++ `Proof.Partial}. The whole-library theorem is open."
      return 0
    IO.println s!"FAIL: {a.name} has no proof yet. Its code and statement pass the audit, but nothing is proved (`proofRoot` and `goal` are not set)."
    return 1
  return 0

/-! ## 4. Command line -/

/-- Everything the command-line tool does for one project. -/
structure Project where
  name : String
  /-- Headers and C files printed by `emit`. -/
  files : List TU
  /-- `emit-abi-check <dir>`: write the layout assertions (if the project has any). -/
  abiCheck : Option (System.FilePath → IO UInt32) := none
  /-- `check-api <header>`: compare contracts and exports with the public header. -/
  apiCheck : Option (System.FilePath → IO UInt32) := none
  /-- `check-tcb`: the trusted-base audit. -/
  audit : Audit

/-- `main` of a project's tool: `emit <dir>`, `emit-abi-check <dir>`, `check-api <header>`,
`check-tcb`, and `theorem` (prints the proof's root module and the theorem, for external checkers). -/
def main (p : Project) (args : List String) : IO UInt32 := do
  let usage : IO UInt32 := do
    IO.eprintln s!"usage: {p.name} (emit <dir> | emit-abi-check <dir> | check-api <header> | check-tcb | check-partial | theorem)"
    return 1
  match args, p.abiCheck, p.apiCheck with
  | ["emit", dir], _, _ => emit p.files ⟨dir⟩; return 0
  | ["emit-abi-check", dir], some f, _ => f ⟨dir⟩
  | ["check-api", header], _, some f => f ⟨header⟩
  | ["check-tcb"], _, _ => checkTcb p.audit
  | ["check-partial"], _, _ => checkTcb p.audit (parts := true)
  | ["theorem"], _, _ =>
    match p.audit.proofRoot, p.audit.proof with
    | some r, some t => IO.println s!"{r} {t}"; return 0
    | _, _ => IO.eprintln s!"{p.name} has no proof yet"; return 1
  | _, _, _ => usage

end C99.Tool

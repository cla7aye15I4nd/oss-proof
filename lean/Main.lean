import Lean
import C99
import X86_64
import C99.Component
import Zlib
import OpenSSL
import Brotli
import Zstd
import Nghttp2
import Nghttp3
import Ngtcp2
import Libpsl
import Libidn2
import Libssh2
import Rtmpdump
import Krb5
import OpenLDAP
import C99.Logic
import Curl

/-!
# `proof-examples` — Unified CLI & Kernel TCB Auditor

Provides:
- `emit-asm <dir>`: emits Lean-verified x86-64 GAS assembly TUs
- `emit-c <dir>`: emits Lean-verified C99 translation units
- `check-tcb`: runs kernel import/axiom verification, source `sorry`/`axiom`
  scan, TCB token hygiene audit, and LOC budget checks
-/

private def safetyUnits : List C99.CodeUnit :=
  Brotli.codeUnits ++
  Curl.codeUnits ++
  Krb5.codeUnits ++
  Libidn2.codeUnits ++
  Libpsl.codeUnits ++
  Libssh2.codeUnits ++
  Nghttp2.codeUnits ++
  Nghttp3.codeUnits ++
  Ngtcp2.codeUnits ++
  OpenLDAP.codeUnits ++
  OpenSSL.codeUnits ++
  Rtmpdump.codeUnits ++
  Zlib.codeUnits ++
  Zstd.codeUnits

private def writeAsmSources (dir : System.FilePath) : IO Unit := do
  IO.FS.createDirAll dir
  for tu in [OpenSSL.opensslCleanseTU] do
    IO.FS.writeFile (dir / tu.fileName) (X86_64.EmitAsm.emitAsmTU tu)

private def writeCSources (dir : System.FilePath) : IO Unit := do
  IO.FS.createDirAll dir
  for tu in [Curl.Smoke.curlSmokeTU] do
    IO.FS.writeFile (dir / tu.fileName) (C99.EmitC.emitTU tu)
  -- Preserve the header-based C fidelity fixtures and their public output paths.
  let zlibDir := dir / "zlib"
  IO.FS.createDirAll zlibDir
  for tu in Zlib.Headers.allABIHeaders do
    IO.FS.writeFile (zlibDir / tu.fileName) (C99.EmitC.emitTU tu)
  for u in safetyUnits do
    let path := dir / u.group / u.source
    if let some parent := path.parent then IO.FS.createDirAll parent
    IO.FS.writeFile path (C99.EmitC.emitTU u.tu)
  IO.FS.writeFile (dir / "libpsl" / Libpsl.Code.src.Lookup.lookupTU.fileName)
    (C99.EmitC.emitTU Libpsl.Code.src.Lookup.lookupTU)

/-! ## TCB Hygiene, Axiom Audit, and LOC Budgets (`check-tcb`) -/

private def coreC99TcbFiles : List String := [
  "lean/framework/C99/AST.lean",
  "lean/framework/C99/Mem.lean",
  "lean/framework/C99/Libc.lean",
  "lean/framework/C99/Semantics.lean",
  "lean/framework/C99/EmitC.lean",
  "lean/framework/C99.lean"
]

private def coreContractFiles : List String := ["lean/framework/C99/DSL/Contract.lean"]

private def coreX86TcbFiles : List String := [
  "lean/framework/X86_64/AST.lean",
  "lean/framework/X86_64/Semantics.lean",
  "lean/framework/X86_64/ABI.lean",
  "lean/framework/X86_64/EmitAsm.lean",
  "lean/framework/X86_64.lean"
]

private def specFiles : List String := [
  "lean/framework/C99/Ownership.lean",
  "lean/framework/C99/Component.lean",
  "lean/framework/C99/Composition.lean",
  "lean/framework/C99/Policy.lean",
  "lean/framework/X86_64/Composition.lean",
  "lean/projects/Curl/Target.lean"
]

private def maxCoreC99Loc : Nat := 3000
private def maxCoreX86Loc : Nat := 800
private def maxSpecLoc : Nat := 600

private def forbiddenAppTokens : List String := [
  "curl", "openssl", "OPENSSL", "zlib", "ZLIB",
  "brotli", "zstd", "nghttp2", "nghttp3", "ngtcp2",
  "libpsl", "libidn2", "libssh2", "librtmp", "krb5", "openldap"
]

private def coreC99TcbModules : List Lean.Name := [
  `C99.AST, `C99.Mem, `C99.Libc, `C99.Semantics, `C99.EmitC, `C99, `C99.DSL.Contract
]

private def coreX86TcbModules : List Lean.Name := [
  `X86_64.AST, `X86_64.Semantics, `X86_64.ABI, `X86_64.EmitAsm, `X86_64
]

private def allowedAxioms : List Lean.Name := [``propext, ``Classical.choice, ``Quot.sound]

private def isIdentStartByte (b : UInt8) : Bool :=
  (b >= 65 && b <= 90) || (b >= 97 && b <= 122) || b == 95

private def isIdentCharByte (b : UInt8) : Bool :=
  isIdentStartByte b || (b >= 48 && b <= 57)

private def countLines (text : String) : Nat :=
  if text.isEmpty then 0
  else Id.run do
    let bs := text.toUTF8
    let mut lines := 1
    for i in [:bs.size] do
      if bs[i]! == 10 then
        lines := lines + 1
    return if bs[bs.size - 1]! == 10 then lines - 1 else lines

private def scanWordsInLean (stripStrings : Bool) (text : String) (words : List String) :
    List (Nat × String) := Id.run do
  let bs := text.toUTF8
  let n := bs.size
  let wordBytes := words.toArray.map fun w => (w, w.toUTF8)
  let mut hits : Array (Nat × String) := #[]
  let mut i := 0
  let mut line := 1
  let mut blockDepth : Nat := 0
  let mut inLine := false
  let mut inStr := false
  let mut inChr := false
  while i < n do
    let ch := bs[i]!
    let nxt := if i + 1 < n then bs[i + 1]! else 0
    if inLine then
      if ch == 10 then
        inLine := false
        line := line + 1
      i := i + 1
    else if blockDepth > 0 then
      if ch == 47 && nxt == 45 then
        blockDepth := blockDepth + 1
        i := i + 2
      else if ch == 45 && nxt == 47 then
        blockDepth := blockDepth - 1
        i := i + 2
      else
        if ch == 10 then line := line + 1
        i := i + 1
    else if inStr then
      if ch == 92 && i + 1 < n then
        if nxt == 10 then line := line + 1
        i := i + 2
      else if ch == 34 then
        inStr := false
        i := i + 1
      else if !stripStrings && isIdentStartByte ch then
        let start := i
        let mut stop := i + 1
        while stop < n && isIdentCharByte bs[stop]! do
          stop := stop + 1
        let tokLen := stop - start
        for (w, wbs) in wordBytes do
          if wbs.size == tokLen then
            let mut eq := true
            for j in [:tokLen] do
              if bs[start + j]! != wbs[j]! then
                eq := false
                break
            if eq then
              hits := hits.push (line, w)
        i := stop
      else
        if ch == 10 then line := line + 1
        i := i + 1
    else if inChr then
      if ch == 92 && i + 1 < n then
        if nxt == 10 then line := line + 1
        i := i + 2
      else if ch == 39 then
        inChr := false
        i := i + 1
      else
        if ch == 10 then line := line + 1
        i := i + 1
    else
      if ch == 45 && nxt == 45 then
        inLine := true
        i := i + 2
      else if ch == 47 && nxt == 45 then
        blockDepth := 1
        i := i + 2
      else if ch == 34 then
        inStr := true
        i := i + 1
      else if stripStrings && ch == 39 && i + 2 < n && (bs[i + 1]! == 92 || bs[i + 2]! == 39) then
        inChr := true
        i := i + 1
      else if isIdentStartByte ch then
        let start := i
        let mut stop := i + 1
        while stop < n && isIdentCharByte bs[stop]! do
          stop := stop + 1
        let tokLen := stop - start
        for (w, wbs) in wordBytes do
          if wbs.size == tokLen then
            let mut eq := true
            for j in [:tokLen] do
              if bs[start + j]! != wbs[j]! then
                eq := false
                break
            if eq then
              hits := hits.push (line, w)
        i := stop
      else
        if ch == 10 then line := line + 1
        i := i + 1
  return hits.toList

private partial def collectLeanFiles (dir : System.FilePath) : IO (Array System.FilePath) := do
  let entries ← dir.readDir
  let mut acc : Array System.FilePath := #[]
  for e in entries do
    if (← e.path.isDir) then
      acc := acc ++ (← collectLeanFiles e.path)
    else if e.path.extension == some "lean" then
      acc := acc.push e.path
  return acc

/-- Every verified project is a peer library; none is subordinate to another. -/
private def projectLibs : List Lean.Name := [
  `Curl, `Zlib, `OpenSSL, `Brotli, `Zstd, `Nghttp2, `Nghttp3, `Ngtcp2,
  `Libpsl, `Libidn2, `Libssh2, `Rtmpdump, `Krb5, `OpenLDAP
]

private def isProjectModule (m : Lean.Name) : Bool :=
  projectLibs.any (·.isPrefixOf m)

private def isLocalModule (m : Lean.Name) : Bool :=
  (`C99).isPrefixOf m || (`X86_64).isPrefixOf m || isProjectModule m

private def isAppModule (m : Lean.Name) : Bool :=
  isProjectModule m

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

/-- A fresh replay checks the full import closure. Keep exactly the requested modules
that no other requested module imports, using the compiled module headers. -/
private def runKernelRoots (modules : List Lean.Name) : IO UInt32 := do
  if modules.isEmpty then
    IO.eprintln "kernel-roots requires at least one module"
    return 1
  Lean.initSearchPath (← Lean.findSysroot) [System.FilePath.mk ".lake/build/lib/lean"]
  let env ← Lean.importModules (modules.toArray.map fun m => { module := m }) {}
  let mut imported : Lean.NameSet := {}
  for data in env.header.moduleData do
    for imp in data.imports do
      imported := imported.insert imp.module
  let roots := modules.eraseDups.filter (!imported.contains ·)
  if roots.isEmpty then
    throw <| IO.userError "no kernel replay root in the requested modules"
  for m in roots do
    IO.println m
  return 0

private def checkKernelEnv (proofModules : List Lean.Name) : IO (Option String) := do
  Lean.initSearchPath (← Lean.findSysroot) [System.FilePath.mk ".lake/build/lib/lean"]
  let modules := ([`C99.Composition, `X86_64.Composition, `C99.Proof, `C99.Logic, `X86_64.Proof] ++ projectLibs ++ proofModules).eraseDups
  let env ← Lean.importModules (modules.toArray.map fun m => { module := m }) {}
  match transitiveImports env (coreC99TcbModules ++ coreX86TcbModules) with
  | .error e => return some e
  | .ok mods =>
    let appMods := mods.filter isAppModule
    if !appMods.isEmpty then
      return some s!"Core TCB modules transitively import project modules: {appMods}"
  match transitiveImports env coreC99TcbModules with
  | .error e => return some e
  | .ok mods =>
    let x86Mods := mods.filter ((`X86_64).isPrefixOf ·)
    if !x86Mods.isEmpty then
      return some s!"Core C99 TCB modules transitively import X86_64 modules: {x86Mods}"

  let modNames := env.header.moduleNames
  let mut targets : Array Lean.Name := #[
    ``Curl.Target.Goal.curl_cli_safety,
    ``OpenSSL.openssl_cleanse_contract_safe,
    ``Curl.Smoke.curl_secure_zero_safe_and_terminates
  ]
  for (cname, _) in env.constants do
    if let some idx := env.getModuleIdxFor? cname then
      if isLocalModule modNames[idx]! then
        targets := targets.push cname

  -- Proofs share large parts of their dependency graph. Visit each kernel declaration
  -- once across all targets, including opaque values and inductive constructors.
  let kernel := env.toKernelEnv
  let mut seen : Lean.NameSet := {}
  for root in targets do
    let mut pending := [root]
    while let name :: rest := pending do
      pending := rest
      if seen.contains name then continue
      seen := seen.insert name
      let some decl := kernel.find? name
        | return some s!"missing kernel declaration `{name}` reachable from `{root}`"
      if let .axiomInfo _ := decl then
        if !allowedAxioms.contains name then
          return some s!"disallowed axiom `{name}` reachable from `{root}`"
      for dep in decl.getUsedConstantsAsSet do
        pending := dep :: pending
  return none

private def runCheckTcb (proofModules : List Lean.Name) : IO UInt32 := do
  if let some err ← checkKernelEnv proofModules then
    IO.eprintln s!"Kernel check failed: {err}"
    return 1

  let files := (← collectLeanFiles ⟨"lean"⟩).qsort (·.toString < ·.toString)
  let mut sorryHits : List String := []
  let mut axiomHits : List String := []
  for p in files do
    let text ← IO.FS.readFile p
    for (ln, w) in scanWordsInLean true text ["sorry", "axiom"] do
      if w == "sorry" then sorryHits := sorryHits ++ [s!"{p}:{ln}"]
      else axiomHits := axiomHits ++ [s!"{p}:{ln}"]
  if !sorryHits.isEmpty then
    IO.eprintln s!"Found `sorry` in: {sorryHits}"
    return 1
  if !axiomHits.isEmpty then
    IO.eprintln s!"Found `axiom` in: {axiomHits}"
    return 1

  let mut appLeaks : List String := []
  for rel in coreC99TcbFiles ++ coreContractFiles ++ coreX86TcbFiles do
    let text ← IO.FS.readFile ⟨rel⟩
    for (ln, tok) in scanWordsInLean false text forbiddenAppTokens do
      appLeaks := appLeaks ++ [s!"{rel}:{ln} ({tok})"]
  if !appLeaks.isEmpty then
    IO.eprintln s!"Found app-specific token in Core TCB: {appLeaks}"
    return 1

  let countList (rels : List String) : IO Nat :=
    rels.foldlM (fun acc rel => do return acc + countLines (← IO.FS.readFile ⟨rel⟩)) 0
  let coreC99Loc ← countList coreC99TcbFiles
  let coreX86Loc ← countList coreX86TcbFiles
  let contractLoc ← countList coreContractFiles
  let specLoc ← countList specFiles

  if coreC99Loc > maxCoreC99Loc then
    IO.eprintln s!"Core C99 TCB LOC {coreC99Loc} exceeds budget {maxCoreC99Loc}"
    return 1
  if coreX86Loc > maxCoreX86Loc then
    IO.eprintln s!"Core X86_64 TCB LOC {coreX86Loc} exceeds budget {maxCoreX86Loc}"
    return 1
  if specLoc > maxSpecLoc then
    IO.eprintln s!"Spec LOC {specLoc} exceeds budget {maxSpecLoc}"
    return 1

  IO.println "TCB & Cleanliness Audit Summary:"
  IO.println s!"  Core C99 TCB (AST, Mem, Libc, Semantics, EmitC, C99): {coreC99Loc} LOC (limit {maxCoreC99Loc})"
  IO.println s!"  Core X86_64 TCB (AST, Semantics, ABI, EmitAsm, X86_64): {coreX86Loc} LOC (limit {maxCoreX86Loc})"
  IO.println s!"  Verus Contract Interface (C99/DSL/Contract):          {contractLoc} LOC"
  IO.println s!"  Contracts and composition:                   {specLoc} LOC (limit {maxSpecLoc})"
  IO.println "  Cleanliness: 0 sorry, 0 axiom, 0 app tokens in Core TCB (kernel + source verified)."
  return 0

/-! ## Progress (`status`) -/

private def checkedBodies : List Lean.Name := c_checked_bodies%

private def isChecked (u : C99.CodeUnit) (symbol : String) : Bool :=
  checkedBodies.contains (C99.DSL.fnDeclName u.tuName symbol)

/-- Machine-readable work for each body of every registered upstream C unit. -/
private def runInventory : IO UInt32 := do
  for u in safetyUnits do
    IO.println (Lean.Json.compress (Lean.Json.mkObj [
      ("project", Lean.toJson u.project), ("source", Lean.toJson u.source),
      ("group", Lean.toJson u.group), ("module", Lean.toJson u.codeModule),
      ("functions", Lean.toJson u.functions), ("reviewed", Lean.toJson u.reviewed),
      ("proved", Lean.toJson (u.functions.filter (isChecked u))), ("assumed", Lean.toJson u.assumed)]))
  return 0


private def pad (s : String) (n : Nat) : String :=
  s ++ String.ofList (List.replicate (n - s.length) ' ')

private def runStatus : IO UInt32 := do
  IO.println s!"{pad "project" 10}{pad "file" 40}{pad "functions" 11}{pad "specified" 11}{pad "verified" 10}assumed"
  let mut totFns := 0
  let mut totVerified := 0
  for u in safetyUnits do
    let fns := u.functions
    let spec := fns.filter (u.reviewed.contains ·)
    let verified := (fns.filter (isChecked u)).length
    totFns := totFns + fns.length
    totVerified := totVerified + verified
    IO.println s!"{pad u.project 10}{pad u.source 40}{pad (toString fns.length) 11}{pad (toString spec.length) 11}{pad (toString verified) 10}{u.assumed}"
  IO.println ""
  IO.println s!"functions in the {safetyUnits.length} registered translation units: {totFns}"
  IO.println s!"functions with a checked body theorem: {totVerified}"
  return 0

def main (args : List String) : IO UInt32 := do
  match args with
  | ["emit-asm", dir] =>
    writeAsmSources ⟨dir⟩
    return 0
  | ["emit-c", dir] =>
    writeCSources ⟨dir⟩
    return 0
  | "check-tcb" :: modules =>
    runCheckTcb (modules.map String.toName)
  | "kernel-roots" :: modules =>
    runKernelRoots (modules.map String.toName)
  | ["inventory"] => runInventory
  | ["status"] =>
    runStatus
  | _ =>
    IO.eprintln "usage: proof-examples (emit-asm|emit-c) <dir> | proof-examples check-tcb [modules...] | proof-examples kernel-roots <modules...> | proof-examples inventory | proof-examples status"
    return 1

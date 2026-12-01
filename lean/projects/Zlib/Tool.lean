import C99.Tool
import Zlib
import Zlib.Safety
import Zlib.Clients
import Zlib.Code.«@test».examples.«zran.c»

/-!
# zlib's entry in the command-line tool (`Zlib.Tool`)

What `lake exe zlib …` needs to know about zlib: which structs get layout assertions against which
reference headers, how the public API is read from `zlib.h`, and what the trusted-base audit covers.
-/

namespace Zlib.Tool

open C99 Machine C99.Tool

/-! ## Layout assertions -/

private def deflateAbiStructs : List AbiStruct := [
  { tag := "z_stream_s",         refCTy := "struct z_stream_s",  leanCTy := "struct z_stream_s" },
  { tag := "gz_header_s",        refCTy := "struct gz_header_s", leanCTy := "struct gz_header_s" },
  { tag := "ct_data_s",          refCTy := "ct_data",            leanCTy := "struct ct_data_s" },
  { tag := "static_tree_desc_s", refCTy := "static_tree_desc",   leanCTy := "struct static_tree_desc_s" },
  { tag := "tree_desc_s",        refCTy := "tree_desc",          leanCTy := "struct tree_desc_s" },
  { tag := "internal_state",     refCTy := "deflate_state",      leanCTy := "struct internal_state" }
]

private def inflateAbiStructs : List AbiStruct := [
  { tag := "code",          refCTy := "code",                 leanCTy := "code" },
  { tag := "inflate_state", refCTy := "struct inflate_state", leanCTy := "struct inflate_state" }
]

private def gzAbiStructs : List AbiStruct := [
  { tag := "gzFile_s", refCTy := "struct gzFile_s", leanCTy := "struct gzFile_s" },
  { tag := "gz_state", refCTy := "gz_state",        leanCTy := "gz_state" }
]

private def abiCheck (dir : System.FilePath) : IO UInt32 := do
  let allSpecs := deflateAbiStructs ++ inflateAbiStructs ++ gzAbiStructs
  let units : List AbiCheckUnit := [
    { fileName := "abi_check_ref_deflate.c", structs := deflateAbiStructs, useLeanTy := false,
      includes := ["#include <stddef.h>", "#include \"zlib.h\"", "#include \"deflate.h\"", "#include \"ref_static_tree_desc.h\""] },
    { fileName := "abi_check_ref_inflate.c", structs := inflateAbiStructs, useLeanTy := false,
      includes := ["#include <stddef.h>", "#include \"zutil.h\"", "#include \"inftrees.h\"", "#include \"inflate.h\""] },
    { fileName := "abi_check_ref_gz.c", structs := gzAbiStructs, useLeanTy := false,
      includes := ["#include <stddef.h>", "#include \"gzguts.h\""] },
    { fileName := "abi_check_lean.c", structs := allSpecs, useLeanTy := true,
      includes := ["#include <stddef.h>", "#include \"abi_deflate.h\"", "#include \"abi_inflate.h\"", "#include \"abi_gz.h\""] }
  ]
  match ← emitAbiChecks Zlib.prog.tags units dir with
  | .error err =>
    IO.eprintln s!"emit-abi-check error: {err}"
    return 1
  | .ok leanFields =>
    if allSpecs.length != 10 || leanFields != 163 then
      IO.eprintln s!"unexpected ABI count: {allSpecs.length} structs, {leanFields} fields (expected 10, 163)"
      return 1
    IO.println s!"Emitted ABI _Static_assert checks: {allSpecs.length} structs, {leanFields} fields"
    return 0

/-- Compare each private MiniZip layout used by the embedded-stream proofs with
the corresponding C translation unit. Private typedefs are visible after including the C file. -/
def miniZipAbiCheck (dir : System.FilePath) : IO UInt32 := do
  let same (name : String) : AbiStruct := ⟨name, name, name⟩
  let units := [
    (Zlib.MiniZip.zip.sourceTU, "abi_zip.c", [same "zip64_internal", same "curfile64_info"]),
    (Zlib.MiniZip.unzip.sourceTU, "abi_unzip.c", [same "unz64_s", same "file_in_zip64_read_info_s",
      ⟨"unz_global_info64_s", "unz_global_info64", "unz_global_info64"⟩])]
  for (tu, fileName, structs) in units do
    let unit : AbiCheckUnit := {
      fileName, includes := [s!"#include \"{tu.fileName}\"", "#include <stddef.h>"]
      structs, useLeanTy := true }
    match ← emitAbiChecks (collectTagEnv tu.items) [unit] dir with
    | .error err => IO.eprintln err; return 1
    | .ok fields => IO.println s!"{tu.fileName} ABI layout checks cover {structs.length} structs and {fields} fields"
  return 0

/-! ## Public API, read from `zlib.h` -/

/-- The function names declared `ZEXTERN … ZEXPORT name(` in a piece of `zlib.h`. -/
private def extractZlibExports (src : String) : List String := Id.run do
  let cs := (stripCComments src).toList.toArray
  let n := cs.size
  let mut out : Array String := #[]
  let mut i := 0
  while i < n do
    if matchWordAt cs i "ZEXTERN" then
      let mut j := i + 7
      while j < n && cs[j]! != ';' do
        let zexpLen :=
          if matchWordAt cs j "ZEXPORTVA" then 9
          else if matchWordAt cs j "ZEXPORT" then 7
          else 0
        if zexpLen > 0 then
          let mut k := j + zexpLen
          while k < n && isCWhitespace cs[k]! do
            k := k + 1
          if k < n && isIdentStart cs[k]! then
            let idStart := k
            while k < n && isIdentChar cs[k]! do
              k := k + 1
            let name := String.ofList (cs.extract idStart k).toList
            let mut p := k
            while p < n && isCWhitespace cs[p]! do
              p := p + 1
            if p < n && cs[p]! == '(' then
              out := out.push name
              while j < n && cs[j]! != ';' do
                j := j + 1
              j := j - 1
        j := j + 1
      i := j + 1
    else
      i := i + 1
  return out.toList

private def apiCheck (zlibHPath : System.FilePath) : IO UInt32 := do
  let text ← IO.FS.readFile zlibHPath
  let marker := "/* undocumented functions (not part of the zlib API) */"
  let parts := text.splitOn marker
  if parts.length < 2 then
    IO.eprintln s!"missing marker `{marker}` in {zlibHPath}"
    return 1
  let documented := extractZlibExports parts.head!
  let undocumented := extractZlibExports (String.intercalate marker parts.tail!)
  -- `gzopen_w` exists on Windows only.
  checkApi Zlib.prog Zlib.allTUs Zlib.allContracts
    { documented, exports := documented ++ undocumented.filter (· != "gzopen_w") }

/-! ## Trusted-base audit -/

private def forbiddenTokens : List String := [
  "z_stream", "deflate", "inflate", "adler32", "crc32",
  "gzFile", "gz_header", "zlib", "ZLIB", "Z_OK", "Z_STREAM_ERROR"
]

def project : Project where
  name := "zlib"
  files := Zlib.allFiles
  abiCheck := some abiCheck
  apiCheck := some apiCheck
  audit := {
    name := "zlib"
    root := `Zlib
    proofRoot := `Zlib.Proof
    goal := ``Zlib.Spec.Goal.libz_safety
    proof := `Zlib.Proof.LibzAsm.libz_safety
    projectDir := "lean/projects/Zlib"
    statementFiles := ["lean/projects/Zlib/Contract.lean", "lean/projects/Zlib/Safety.lean"]
    statementModules := [`Zlib.Safety]
    maxStatementLoc := 400
    codeFiles := ["lean/projects/Zlib.lean", "lean/projects/Zlib/Clients.lean",
      "lean/projects/Zlib/Code/examples/segmented-header.c.lean"] ++
      (Zlib.Clients.examples ++ Zlib.Clients.contrib).map (fun tu => s!"lean/projects/Zlib/Code/{tu.fileName}.lean") ++ [
      "abi.h", "adler32.c", "compress.c", "crc32.c", "crc32.h", "deflate.c", "gzclose.c", "gzlib.c",
      "gzread.c", "gzwrite.c", "infback.c", "inffast.c", "inffixed.h", "inflate.c", "inftrees.c",
      "trees.c", "trees.h", "uncompr.c", "zutil.c"].map (s!"lean/projects/Zlib/Code/{·}.lean")
    forbiddenTokens := forbiddenTokens }

end Zlib.Tool

/-- `lake exe zlib …` -/
def main (args : List String) : IO UInt32 := do
  match args with
  | ["emit-clients", dir] =>
    C99.Tool.emit Zlib.Clients.allFiles ⟨dir⟩
    return 0
  | ["emit-client-abi", dir] => Zlib.Tool.miniZipAbiCheck ⟨dir⟩
  | ["emit-zran-test", dir] =>
    C99.Tool.emit [Zlib.Examples.zranTest.testTU] ⟨dir⟩
    return 0
  | ["client-functions"] =>
    for tu in Zlib.Clients.allFiles do
      for item in tu.items do
        if let .fnDef fn := item then IO.println s!"{tu.fileName}\t{fn.name}"
    return 0
  | _ => C99.Tool.main Zlib.Tool.project args

import C99.Tool
import Libidn2.Safety

namespace Libidn2.Tool

def project : C99.Tool.Project where
  name := "libidn2"
  files := Libidn2.allFiles
  audit := {
    name := "libidn2"
    root := `Libidn2
    proofRoot := `Libidn2.Proof
    goal := ``Libidn2.Spec.Goal.safety
    proof := `Libidn2.Proof.safety
    projectDir := "lean/projects/Libidn2"
    statementFiles := ["lean/projects/Libidn2/Contract.lean", "lean/projects/Libidn2/Safety.lean"]
    statementModules := [`Libidn2.Safety]
    maxStatementLoc := 100
    codeFiles := [
      "lean/projects/Libidn2.lean",
      "lean/projects/Libidn2/Code/lib/free.c.lean",
      "lean/projects/Libidn2/Code/gl/basename-lgpl.c.lean",
      "lean/projects/Libidn2/Code/gl/c-ctype.c.lean",
      "lean/projects/Libidn2/Code/gl/c-strcasecmp.c.lean",
      "lean/projects/Libidn2/Code/gl/c-strncasecmp.c.lean",
      "lean/projects/Libidn2/Code/gl/cloexec.c.lean",
      "lean/projects/Libidn2/Code/gl/fcntl.c.lean",
      "lean/projects/Libidn2/Code/gl/fd-hook.c.lean",
      "lean/projects/Libidn2/Code/gl/fseterr.c.lean",
      "lean/projects/Libidn2/Code/gl/getdelim.c.lean",
      "lean/projects/Libidn2/Code/gl/getline.c.lean",
      "lean/projects/Libidn2/Code/gl/getprogname.c.lean",
      "lean/projects/Libidn2/Code/gl/localcharset.c.lean",
      "lean/projects/Libidn2/Code/gl/malloca.c.lean",
      "lean/projects/Libidn2/Code/gl/progname.c.lean",
      "lean/projects/Libidn2/Code/gl/stat-time.c.lean",
      "lean/projects/Libidn2/Code/gl/stdlib.c.lean",
      "lean/projects/Libidn2/Code/gl/striconveh.c.lean",
      "lean/projects/Libidn2/Code/gl/striconveha.c.lean",
      "lean/projects/Libidn2/Code/gl/string.c.lean",
      "lean/projects/Libidn2/Code/gl/uniconv/u8-conv-from-enc.c.lean",
      "lean/projects/Libidn2/Code/gl/uniconv/u8-strconv-from-enc.c.lean",
      "lean/projects/Libidn2/Code/gl/uniconv/u8-strconv-from-locale.c.lean",
      "lean/projects/Libidn2/Code/gl/uniconv/u8-strconv-to-enc.c.lean",
      "lean/projects/Libidn2/Code/gl/uniconv/u8-strconv-to-locale.c.lean",
      "lean/projects/Libidn2/Code/gl/unictype/bidi_of.c.lean",
      "lean/projects/Libidn2/Code/gl/unictype/categ_M.c.lean",
      "lean/projects/Libidn2/Code/gl/unictype/categ_none.c.lean",
      "lean/projects/Libidn2/Code/gl/unictype/categ_of.c.lean",
      "lean/projects/Libidn2/Code/gl/unictype/categ_test.c.lean",
      "lean/projects/Libidn2/Code/gl/unictype/combiningclass.c.lean",
      "lean/projects/Libidn2/Code/gl/unictype/joiningtype_of.c.lean",
      "lean/projects/Libidn2/Code/gl/unictype/scripts.c.lean",
      "lean/projects/Libidn2/Code/gl/uninorm/canonical-decomposition.c.lean",
      "lean/projects/Libidn2/Code/gl/uninorm/composition.c.lean",
      "lean/projects/Libidn2/Code/gl/uninorm/decompose-internal.c.lean",
      "lean/projects/Libidn2/Code/gl/uninorm/decomposition-table.c.lean",
      "lean/projects/Libidn2/Code/gl/uninorm/nfc.c.lean",
      "lean/projects/Libidn2/Code/gl/uninorm/nfd.c.lean",
      "lean/projects/Libidn2/Code/gl/uninorm/u32-normalize.c.lean",
      "lean/projects/Libidn2/Code/gl/unistd.c.lean",
      "lean/projects/Libidn2/Code/gl/unistr/u32-cmp.c.lean",
      "lean/projects/Libidn2/Code/gl/unistr/u32-cpy-alloc.c.lean",
      "lean/projects/Libidn2/Code/gl/unistr/u32-cpy.c.lean",
      "lean/projects/Libidn2/Code/gl/unistr/u32-mbtouc-unsafe.c.lean",
      "lean/projects/Libidn2/Code/gl/unistr/u32-strlen.c.lean",
      "lean/projects/Libidn2/Code/gl/unistr/u32-to-u8.c.lean",
      "lean/projects/Libidn2/Code/gl/unistr/u32-uctomb.c.lean",
      "lean/projects/Libidn2/Code/gl/unistr/u8-check.c.lean",
      "lean/projects/Libidn2/Code/gl/unistr/u8-mblen.c.lean",
      "lean/projects/Libidn2/Code/gl/unistr/u8-mbtouc-aux.c.lean",
      "lean/projects/Libidn2/Code/gl/unistr/u8-mbtouc-unsafe-aux.c.lean",
      "lean/projects/Libidn2/Code/gl/unistr/u8-mbtouc-unsafe.c.lean",
      "lean/projects/Libidn2/Code/gl/unistr/u8-mbtouc.c.lean",
      "lean/projects/Libidn2/Code/gl/unistr/u8-mbtoucr.c.lean",
      "lean/projects/Libidn2/Code/gl/unistr/u8-prev.c.lean",
      "lean/projects/Libidn2/Code/gl/unistr/u8-strlen.c.lean",
      "lean/projects/Libidn2/Code/gl/unistr/u8-to-u32.c.lean",
      "lean/projects/Libidn2/Code/gl/unistr/u8-uctomb-aux.c.lean",
      "lean/projects/Libidn2/Code/gl/unistr/u8-uctomb.c.lean",
      "lean/projects/Libidn2/Code/gl/version-etc.c.lean",
      "lean/projects/Libidn2/Code/lib/bidi.c.lean",
      "lean/projects/Libidn2/Code/lib/context.c.lean",
      "lean/projects/Libidn2/Code/lib/data.c.lean",
      "lean/projects/Libidn2/Code/lib/decode.c.lean",
      "lean/projects/Libidn2/Code/lib/error.c.lean",
      "lean/projects/Libidn2/Code/lib/idna.c.lean",
      "lean/projects/Libidn2/Code/lib/lookup.c.lean",
      "lean/projects/Libidn2/Code/lib/punycode.c.lean",
      "lean/projects/Libidn2/Code/lib/register.c.lean",
      "lean/projects/Libidn2/Code/lib/tables.c.lean",
      "lean/projects/Libidn2/Code/lib/tr46map.c.lean",
      "lean/projects/Libidn2/Code/lib/version.c.lean"]
    forbiddenTokens := ["idn2_free", "freeTU"] }

end Libidn2.Tool

/-- `lake exe libidn2 …` -/
def main (args : List String) : IO UInt32 := C99.Tool.main Libidn2.Tool.project args

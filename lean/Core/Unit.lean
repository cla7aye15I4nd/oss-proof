import Core.IR

/-! # Translation Units and Program Linking (`Core.Unit`) -/

namespace Core

/-- A single mechanically translated C translation unit. -/
structure TranslationUnit where
  tuId : TUId
  cFile : String
  includes : List String := []
  tags : List RecordLayout := []
  globals : List GlobalDef := []
  fns : List FnDef := []
  extProtos : List FnProto := []
  constAsserts : List (String × Int) := []
  deriving DecidableEq, Repr, Inhabited

/-- Link a list of translation units into a whole `Program`. -/
def linkTUs (tus : List TranslationUnit) : Program :=
  let fns := tus.flatMap (·.fns)
  { tags := tus.foldl (fun m tu => tu.tags.foldl (fun m' r => m'.insertIfNew r.tag r) m) {}
    globals := tus.flatMap (·.globals)
    fns := fns
    fnIndex := buildFnIndex fns
    extProtos := tus.flatMap (·.extProtos) }

end Core

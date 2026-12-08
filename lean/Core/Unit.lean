import Core.IR

/-! # Translation Units and Program Linking (`Core.Unit`) -/

namespace Core

/-- A single mechanically translated C translation unit. -/
structure TranslationUnit where
  tuId : TUId
  cFile : String
  includes : List String := []
  tags : TypeEnv := []
  globals : List GlobalDef := []
  fns : List FnDef := []
  extProtos : List FnProto := []
  constAsserts : List (String × Int) := []
  deriving DecidableEq, Repr, Inhabited

/-- Link a list of translation units into a whole `Program`. -/
def linkTUs (tus : List TranslationUnit) : Program where
  tags := tus.flatMap (·.tags)
  globals := tus.flatMap (·.globals)
  fns := tus.flatMap (·.fns)
  extProtos := tus.flatMap (·.extProtos)

end Core

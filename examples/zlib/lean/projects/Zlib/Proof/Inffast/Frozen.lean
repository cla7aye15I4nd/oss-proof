import Zlib.Proof.Core.FrozenSpecs
import Zlib.Proof.Inffast.Basic

/-!
# Concrete `InffastFrozenSpecs` Instantiation (`Zlib.Proof.InffastFrozen`)

Decouples the heavy `Zlib.Proof.Inffast` proof module from `Zlib.Proof.FrozenSpecs`
so upstream edits to `Invariant.lean` or `FrozenSpecs.lean` never trigger a rebuild
of `Inffast.lean` while proving other modules.
-/

namespace Zlib.Proof

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec

/-- Concrete `InffastFrozenSpecs` instance instantiated from `Zlib.Proof.Inffast`. -/
noncomputable def inffastFrozenSpecs {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) :
    InffastFrozenSpecs prog gEnv m0 os0 userExt where
  load64 := load64Spec h userExt
  copy_back := copyBackSpec h userExt
  inflate_fast :=
    { spec := inflateFastLocalCallSpec h userExt
      sym_eq := rfl
      paramTys_eq := rfl
      retTy_eq := rfl
      variadic_eq := rfl
      pre_eq := rfl
      post_eq := rfl }
  toInvariant := inffastSpecs h userExt

end Zlib.Proof

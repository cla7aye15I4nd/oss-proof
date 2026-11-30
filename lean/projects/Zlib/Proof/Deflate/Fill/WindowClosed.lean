import Zlib.Proof.Deflate.Fill.WindowLoopMain

/-!
# `fill_window`: the closed specifications (`Zlib.Proof.DeflateFillWindowClosed`)
-/

namespace Zlib.Proof

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate

/-- `fill_window` against the strengthened postcondition (`FrozenFillWindowPost'` plus progress M4 and
preservation M5), with no further hypothesis. -/
noncomputable def fillWindowSpecStrong {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) :
    FrozenCallSpec prog Zlib.Spec.zlibPointerConfig (Zlib.Spec.zlibExt userExt)
      Zlib.Deflate.deflateTU_fn_fill_window
      (FillWindowPre prog gEnv m0 os0) (FillWindowPostStrong prog gEnv m0 os0) :=
  fillWindowSpec9 h userExt
    (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
      ⟨fun _ => fw_loopLeaves2_of_4 h (fw_loopExit h), by intros; exact fw_loopLeaves2_of_4 h (fw_loopExit h)⟩)

/-- `fill_window` with exactly the type of the `fill_window` field of `FrozenDeflateInternalSpecs`. -/
noncomputable def fillWindowSpecFrozen {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) :
    FrozenCallSpec prog Zlib.Spec.zlibPointerConfig (Zlib.Spec.zlibExt userExt)
      Zlib.Deflate.deflateTU_fn_fill_window
      (FillWindowPre prog gEnv m0 os0) (FrozenFillWindowPost prog gEnv m0 os0) :=
  fwSpecOfStrong (fillWindowSpecStrong h userExt)

end Zlib.Proof

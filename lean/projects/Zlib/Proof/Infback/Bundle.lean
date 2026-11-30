import Zlib.Proof.Infback.Main.Main24
import Zlib.Proof.Infback.Modes.Len.Len61
import Zlib.Proof.Libz.Safety
import Zlib.Proof.Infback.CallbacksIn

/-!
# `Zlib.Proof.InfbackBundle` — the `FrozenInfbackSpecs` producer for `LibzSafety.mkInfback`

`frozenInfbackSpecs h` builds `FrozenInfbackSpecs` (the `inflateBack_safe` field in the
`ContractSafeCb` shape of `Goal.libz_safety`, the other two at `userWrite ∪ userIn`);
`infbackBundleProducer` is the `InfbackBundleProducer` consumed by `libz_safety_of_frozen`.
No hypothesis beyond `InitLibzAllProps`: the window-not-a-stream fact comes from the `inflateBack`
`requires` clause (`ibWinNotStreamPre_holds`, Main17) and the callback clauses `InCellMeta` /
`HeapStable` from the per-call `SafeUserCallbacks` (`ibAfterStateW_of_holds`, Main17).
-/

namespace Zlib.Proof.Infback

open C99 Machine Zlib.Spec Zlib.Proof Zlib.Proof.LibzSafety

/-- `inflateBack` safety at the exact type of `FrozenInfbackSpecs.inflateBack_safe`. -/
theorem inflateBack_safeCb {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {userWrite userIn : BlockSet} {userExt : ExtHandler}
    (h : InitLibzAllProps prog gEnv m0 os0) :
    Zlib.Spec.ContractSafeCb (fun v owned m args =>
        Zlib.Spec.DisjointSets owned userWrite ∧ Zlib.Spec.DisjointSets userIn userWrite ∧
        Zlib.Spec.SafeUserCallbacks prog.tags m0 v owned userWrite userIn userExt ∧
        (∀ sp b, args[0]? = some sp →
          Zlib.Spec.PtrBlock ((Zlib.Spec.readField? prog.tags m sp "z_stream_s" "next_in").getD .null) = some b →
          ¬ userWrite b))
      prog gEnv (Zlib.Spec.zlibExt userExt) (ZlibInv prog gEnv m0 os0) (fun b => userWrite b ∨ userIn b)
      Zlib.Infback.inflateBack_contract :=
  inflateBack_safe_afterState h
    (fun ctx strict => lenTailW_of_copyBody (copyBodyVC_of ⟨_, _, byteCopyVC_holds (ctx := ctx) (strict := strict)⟩))
    (ibAfterStateW_of_holds (ibAfterStateW'_holds h))

/-- The three `inflateBack*` contracts, from `InitLibzAllProps` alone. -/
noncomputable def frozenInfbackSpecs {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) (userWrite userIn : BlockSet) :
    FrozenInfbackSpecs prog gEnv m0 os0 userWrite userIn userExt :=
  { inflateBackInit__safe := inflateBackInit__safe h
    inflateBack_safe := inflateBack_safeCb h
    inflateBackEnd_safe := inflateBackEnd_safe h }

/-- The `InfbackBundleProducer` consumed by `libz_safety_of_frozen`. -/
noncomputable def infbackBundleProducer : InfbackBundleProducer :=
  fun _ _ _ _ h userExt userWrite userIn => frozenInfbackSpecs h userExt userWrite userIn

end Zlib.Proof.Infback

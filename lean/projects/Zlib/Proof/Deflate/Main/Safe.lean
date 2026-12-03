import Zlib.Proof.Deflate.Main.Spec

/-!
# `deflate()` — public `ContractSafe` packaging (`Zlib.Proof.DeflateMainSafe`)

`deflate_safe_of` derives the `deflate_safe` field of `FrozenDeflateExportSpecs` from the frozen
call spec and the named `ZlibInv` bridge `DeflateSafeObl` (contract `requires` ⇒ `DeflatePre`;
`FrozenDeflatePost` ⇒ contract `ensures` + `ZlibInv` preservation).
-/

namespace Zlib.Proof

open C99 Machine C99.Sem C99.Proof VCGen Zlib.Spec Zlib.Deflate

/-- Named hypothesis: the `ZlibInv` pre/post bridge for `deflate`. -/
structure DeflateSafeObl (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (userWrite : BlockSet) :
    Prop where
  preImp : ∀ v owned m os args,
    ZlibInv prog gEnv m0 os0 v owned m os →
    deflate_contract.pre prog.tags owned v m args →
    Zlib.Spec.ArgsWellTyped prog deflate_contract.paramTys false args →
    DeflatePre prog gEnv m0 os0 m os args
  postImp : ∀ v owned m os args ret m' os',
    ZlibInv prog gEnv m0 os0 v owned m os →
    deflate_contract.pre prog.tags owned v m args →
    Zlib.Spec.ArgsWellTyped prog deflate_contract.paramTys false args →
    FrozenDeflatePostC prog gEnv m0 os0 m os args ret m' os' →
    ∃ cv,
      (if deflateTU_fn_deflate.retTy.isVoid = true then cv = .void
        else Sem.castVal m' deflateTU_fn_deflate.retTy ret = some cv) ∧
      ∃ mr mb alloced freed owned' v',
        OSLocalEffect m m' os os' mr mb alloced freed ∧
        (∀ b, (m.blocks b).isSome = true →
          (TouchesBlock mr b ∨ mb b ∨ freed b) →
          owned b ∨ owned' b ∨ deflate_contract.modSet prog.tags owned v m args b ∨
          False ∨ b = os.errnoBlk ∨ os.strerrorBlk = some b ∨ os'.strerrorBlk = some b) ∧
        (∀ b, alloced b → owned' b) ∧
        OwnershipStep m m' owned owned' ∧
        deflate_contract.post prog.tags owned v m args cv m' v' ∧
        ZlibInv prog gEnv m0 os0 v' owned' m' os' ∧
        (deflate_contract.fnName ∈ streamMultiOps →
          (∀ r ∈ mr, (∃ sb soff, args[0]? = some (.ptr sb soff) ∧ 0 ≤ soff.toInt ∧
              r.1 = sb ∧ r.2.1 = soff.toInt.toNat ∧ r.2.2 = soff.toInt.toNat + 112) ∨
            owned r.1 ∨ owned' r.1) ∧
          (∀ b, mb b → owned b ∨ owned' b) ∧
          (∀ b, freed b → owned b))

/-- The `deflate_safe` field of `FrozenDeflateExportSpecs`, from the frozen spec and the bridge. -/
theorem deflate_safe_of {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {userWrite : BlockSet} {userExt : ExtHandler}
    (h : InitLibzAllProps prog gEnv m0 os0)
    (fspec : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) deflateTU_fn_deflate
      (DeflatePre prog gEnv m0 os0) (FrozenDeflatePostC prog gEnv m0 os0))
    (hobl : DeflateSafeObl prog gEnv m0 os0 userWrite) :
    Zlib.Spec.ContractSafe prog gEnv (Zlib.Spec.zlibExt userExt)
      (ZlibInv prog gEnv m0 os0) userWrite Zlib.Deflate.deflate_contract :=
  fspec.to_contractSafe_inv rfl ⟨rfl, rfl⟩ h.prog_fnProtos_deflate rfl
    (fun p hp => by
      simp [deflateTU_fn_deflate] at hp
      rcases hp with rfl | rfl <;> simp [IsSimpleParamTy, CTy.unqual])
    (fun _ _ _ _ hInv hv => hInv.empty_owned hv)
    hobl.preImp hobl.postImp

end Zlib.Proof

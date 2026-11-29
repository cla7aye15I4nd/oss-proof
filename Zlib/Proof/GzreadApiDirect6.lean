import Zlib.Proof.GzreadApiDirect5

/-! # `gzdirect` from the closed `gz_look` spec against `GzrLookAt` (`Zlib.Proof.GzreadApiDirect6`) -/

namespace Zlib.Proof.GzreadApi
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof Zlib.Proof.GzlibCore Zlib.Proof.GzreadRd
  Zlib.Proof.GzwriteApi
set_option maxRecDepth 200000

noncomputable def gzraDirectSpecsA {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (L : FrozenCallSafeSpec prog zlibPointerConfig (zlibExt userExt) gzreadTU_fn_gz_look
      (GzLookPre prog gEnv m0 os0) (Zlib.Proof.GzrLookAt prog gEnv m0 os0)) :
    SafeSpecEnv prog zlibPointerConfig (zlibExt userExt)
  | "gz_look" => some L.spec
  | "gz_skip_have" => some (gzrdSkipHaveSpecCoh h userExt).spec.toSafeSpec
  | _ => none

theorem gzra_gzdirect_vcA {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (L : FrozenCallSafeSpec prog zlibPointerConfig (zlibExt userExt) gzreadTU_fn_gz_look
      (GzLookPre prog gEnv m0 os0) (Zlib.Proof.GzrLookAt prog gEnv m0 os0)) :
    vcFnSafeSplit prog zlibPointerConfig (gzraDirectSpecsA h userExt L) gzreadTU_fn_gzdirect
      (annotateCStmt {} gzreadTU_fn_gzdirect.body) (annotateCStmt {} gzreadTU_fn_gzdirect.body)
      (GzraPre prog gEnv m0 os0) (GzraPost gzraRetI32 prog gEnv m0 os0) := by
  intro m os args _ hlen hpre
  have hpre0 := hpre
  obtain ⟨_, file, rest, rfl, _⟩ := hpre
  have hr : rest = [] := by
    simp only [gzreadTU_fn_gzdirect, List.length_cons, List.length_nil, Bool.false_eq_true, ↓reduceIte] at hlen
    exact List.eq_nil_of_length_eq_zero (by omega)
  subst hr
  have HLs := fun (m1 : Mem) (os1 : OSState) (args : List Val) (_ : false = true → os1.readBudget.isSome = true)
      (hp : GzLookPre prog gEnv m0 os0 m1 os1 args) =>
    (⟨by show L.spec.pre m1 os1 args; rw [L.pre_eq]; exact hp, fun rv m2 os2 hpo => by
      have hpo' : L.spec.post m1 os1 args rv m2 os2 := hpo
      rw [L.post_eq] at hpo'; exact Zlib.Proof.gzr_lookCoh_of_at hpo'⟩ : _ ∧ _)
  have HSs := fun (m1 : Mem) (os1 : OSState) (args : List Val) (_ : false = true → os1.readBudget.isSome = true)
      (hp : GzSkipHavePre prog gEnv m0 os0 m1 os1 args) =>
    (⟨by show (gzrdSkipHaveSpecCoh h userExt).spec.pre m1 os1 args; rw [(gzrdSkipHaveSpecCoh h userExt).pre_eq]; exact hp,
      fun rv m2 os2 hpo => by
      have hpo' : (gzrdSkipHaveSpecCoh h userExt).spec.post m1 os1 args rv m2 os2 := hpo
      rw [(gzrdSkipHaveSpecCoh h userExt).post_eq] at hpo'; exact hpo'⟩ : _ ∧ _)
  refine ⟨fun _ => ?_, fun hbud => ?_⟩
  · show vcStmtGen false prog zlibPointerConfig (gzraDirectSpecsA h userExt L).toContracts
      (prog.fnStatics gzreadTU_fn_gzdirect.name ++ prog.globalEnv) gzreadTU_fn_gzdirect.retTy _
      (fnEntryState gzreadTU_fn_gzdirect m os [file]) _
    rw [show prog.fnStatics gzreadTU_fn_gzdirect.name = [] from h.prog_fnStatics_gzdirect, List.nil_append,
      h.base.globalEnv_eq]
    exact gzra_gzdirect_body h rfl L.sym_eq L.retTy_eq L.paramTys_eq L.variadic_eq HLs rfl
      (gzrdSkipHaveSpecCoh h userExt).sym_eq (gzrdSkipHaveSpecCoh h userExt).retTy_eq
      (gzrdSkipHaveSpecCoh h userExt).paramTys_eq (gzrdSkipHaveSpecCoh h userExt).variadic_eq HSs hpre0
      (fun h => absurd h (by decide))
  · show vcStmtGen true prog zlibPointerConfig (gzraDirectSpecsA h userExt L).toTermSpecs.toContracts
      (prog.fnStatics gzreadTU_fn_gzdirect.name ++ prog.globalEnv) gzreadTU_fn_gzdirect.retTy _
      (fnEntryState gzreadTU_fn_gzdirect m os [file]) _
    rw [show prog.fnStatics gzreadTU_fn_gzdirect.name = [] from h.prog_fnStatics_gzdirect, List.nil_append,
      h.base.globalEnv_eq]
    exact gzra_gzdirect_body h (cL := L.spec.toTermSpec.toCallContract)
      (cS := (gzrdSkipHaveSpecCoh h userExt).spec.toSafeSpec.toTermSpec.toCallContract) rfl L.sym_eq L.retTy_eq
      L.paramTys_eq L.variadic_eq
      (fun m1 os1 args hb hp => ⟨⟨hb rfl, (HLs m1 os1 args (fun h => absurd h (by decide)) hp).1⟩,
        (HLs m1 os1 args (fun h => absurd h (by decide)) hp).2⟩) rfl
      (gzrdSkipHaveSpecCoh h userExt).sym_eq (gzrdSkipHaveSpecCoh h userExt).retTy_eq
      (gzrdSkipHaveSpecCoh h userExt).paramTys_eq (gzrdSkipHaveSpecCoh h userExt).variadic_eq
      (fun m1 os1 args hb hp => ⟨⟨hb rfl, (HSs m1 os1 args (fun h => absurd h (by decide)) hp).1⟩,
        (HSs m1 os1 args (fun h => absurd h (by decide)) hp).2⟩) hpre0 (fun _ => hbud)

/-- `gzdirect` is safe, given the coherent `gz_look` spec and W10. -/
theorem gzra_gzdirect_safeA {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {userWrite : BlockSet} {userExt : ExtHandler} (h : InitLibzAllProps prog gEnv m0 os0)
    (hW10 : ∀ v owned m os, ZlibInv prog gEnv m0 os0 v owned m os → GzwaStrerrorApart v os)
    (L : FrozenCallSafeSpec prog zlibPointerConfig (zlibExt userExt) gzreadTU_fn_gz_look
      (GzLookPre prog gEnv m0 os0) (Zlib.Proof.GzrLookAt prog gEnv m0 os0)) :
    ContractSafe prog gEnv (zlibExt userExt) (ZlibInv prog gEnv m0 os0) userWrite gzdirect_contract :=
  gzra_gzdirect_safeOfVC h hW10 (gzra_gzdirect_vcA h userExt L)

end Zlib.Proof.GzreadApi

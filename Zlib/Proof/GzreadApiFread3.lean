import Zlib.Proof.GzreadApiFread2

/-! # `gzfread`: the body VC and `ContractSafe` (`Zlib.Proof.GzreadApiFread3`)

`gzra_gzfread_safe h hW10 R`: `ContractSafe` of `gzfread` from the closed `gz_read` spec `R` and W10. -/

namespace Zlib.Proof.GzreadApi
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof Zlib.Proof.GzlibCore Zlib.Proof.GzreadRd
  Zlib.Proof.GzreadPub Zlib.Proof.GzwriteApi
set_option maxRecDepth 200000

theorem gzra_fread_vc {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (R : FrozenCallSafeSpec prog zlibPointerConfig (zlibExt userExt) gzreadTU_fn_gz_read
      (GzReadPre prog gEnv m0 os0) (FrozenGzReadPostCoh prog gEnv m0 os0))
    :
    vcFnSafeSplit prog zlibPointerConfig (gzraReadSpecs h userExt R) gzreadTU_fn_gzfread
      (annotateCStmt {} gzreadTU_fn_gzfread.body) (annotateCStmt {} gzreadTU_fn_gzfread.body)
      (GzraPreWX (GzraFreadExtra prog gEnv) 3 prog gEnv m0 os0) (GzraPostW gzraRetU64W 3 0 prog gEnv m0 os0) := by
  intro m os args hty _ hpre
  obtain ⟨buf, size, nitems, file, rfl, -⟩ := hpre.2.1
  have hbufT : ValScalarTyped gzraVoidpTy buf :=
    hty ({ name := "buf", ty := gzraVoidpTy }, buf) (by simp [gzreadTU_fn_gzfread])
  have FE := gzra_safeFacts (gz_errorCoreSpec h userExt).toSafeSpec
  have FR := gzra_safeFacts R
  refine ⟨fun _ => ?_, fun hbud => ?_⟩
  · show vcStmtGen false prog zlibPointerConfig (gzraReadSpecs h userExt R).toContracts
      (prog.fnStatics gzreadTU_fn_gzfread.name ++ prog.globalEnv) gzreadTU_fn_gzfread.retTy _
      (fnEntryState gzreadTU_fn_gzfread m os [buf, .int .u64 size, .int .u64 nitems, file]) _
    rw [show prog.fnStatics gzreadTU_fn_gzfread.name = [] from h.prog_fnStatics_gzfread, List.nil_append,
      h.base.globalEnv_eq]
    exact gzra_fread_body h rfl (gz_errorCoreSpec h userExt).sym_eq (gz_errorCoreSpec h userExt).retTy_eq
      (gz_errorCoreSpec h userExt).paramTys_eq (gz_errorCoreSpec h userExt).variadic_eq
      (fun m1 os1 args _ hp => FE m1 os1 args hp)
      (gzra_fread_tail h rfl (gz_errorCoreSpec h userExt).sym_eq (gz_errorCoreSpec h userExt).retTy_eq
        (gz_errorCoreSpec h userExt).paramTys_eq (gz_errorCoreSpec h userExt).variadic_eq
        (fun m1 os1 args _ hp => FE m1 os1 args hp)
        rfl R.sym_eq R.retTy_eq R.paramTys_eq R.variadic_eq (fun m1 os1 args _ hp => FR m1 os1 args hp))
      hpre hbufT (fun h => absurd h (by decide))
  · show vcStmtGen true prog zlibPointerConfig (gzraReadSpecs h userExt R).toTermSpecs.toContracts
      (prog.fnStatics gzreadTU_fn_gzfread.name ++ prog.globalEnv) gzreadTU_fn_gzfread.retTy _
      (fnEntryState gzreadTU_fn_gzfread m os [buf, .int .u64 size, .int .u64 nitems, file]) _
    rw [show prog.fnStatics gzreadTU_fn_gzfread.name = [] from h.prog_fnStatics_gzfread, List.nil_append,
      h.base.globalEnv_eq]
    exact gzra_fread_body h (cE := (gz_errorCoreSpec h userExt).toSafeSpec.spec.toTermSpec.toCallContract) rfl
      (gz_errorCoreSpec h userExt).sym_eq (gz_errorCoreSpec h userExt).retTy_eq
      (gz_errorCoreSpec h userExt).paramTys_eq (gz_errorCoreSpec h userExt).variadic_eq
      (fun m1 os1 args hb hp => ⟨⟨hb rfl, (FE m1 os1 args hp).1⟩, (FE m1 os1 args hp).2⟩)
      (gzra_fread_tail h (cE := (gz_errorCoreSpec h userExt).toSafeSpec.spec.toTermSpec.toCallContract)
        (cR := R.spec.toTermSpec.toCallContract) rfl
        (gz_errorCoreSpec h userExt).sym_eq (gz_errorCoreSpec h userExt).retTy_eq
        (gz_errorCoreSpec h userExt).paramTys_eq (gz_errorCoreSpec h userExt).variadic_eq
        (fun m1 os1 args hb hp => ⟨⟨hb rfl, (FE m1 os1 args hp).1⟩, (FE m1 os1 args hp).2⟩)
        rfl R.sym_eq R.retTy_eq R.paramTys_eq R.variadic_eq
        (fun m1 os1 args hb hp => ⟨⟨hb rfl, (FR m1 os1 args hp).1⟩, (FR m1 os1 args hp).2⟩))
      hpre hbufT (fun _ => hbud)

/-- `gzfread` is safe, from the closed `gz_read` spec and W10. -/
theorem gzra_gzfread_safe {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {userWrite : BlockSet} {userExt : ExtHandler} (h : InitLibzAllProps prog gEnv m0 os0)
    (hW10 : ∀ v owned m os, ZlibInv prog gEnv m0 os0 v owned m os → GzwaStrerrorApart v os)
    (R : FrozenCallSafeSpec prog zlibPointerConfig (zlibExt userExt) gzreadTU_fn_gz_read
      (GzReadPre prog gEnv m0 os0) (FrozenGzReadPostCoh prog gEnv m0 os0))
    :
    ContractSafe prog gEnv (zlibExt userExt) (ZlibInv prog gEnv m0 os0) userWrite gzfread_contract := by
  refine gzra_safe_of_bodyWX (fi := 3) (bi := 0) hW10 h.prog_fns_gzfread rfl ⟨rfl, rfl⟩ h.prog_fnProtos_gzfread rfl
    (fun q hq => by
      simp only [gzreadTU_fn_gzfread, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl <;> trivial)
    (erase_annotateCStmt _ _) (erase_annotateCStmt _ _) rfl (fun _ _ ⟨r, hr⟩ => hr ▸ ⟨r, rfl⟩)
    (by simp [gzfread_contract, gzreadTU_fn_gzfread, CTy.unqual])
    (fun _ v _ args hcp => by
      dsimp only [gzfread_contract] at hcp; split at hcp
      · rename_i _ _ _ f; exact ⟨f, rfl, hcp.1.1⟩
      · exact False.elim hcp)
    (fun v owned m os args hInv hcp hdis => by
      dsimp only [gzfread_contract] at hcp; split at hcp
      · rename_i b s n f
        refine ⟨b, s, n, f, rfl, hcp.2, hdis b (by simp), fun gw hf hgw hmode => ?_⟩
        obtain ⟨⟨hrd, hdo⟩, _⟩ := hcp
        rcases hrd with hn | ⟨_, gb, hpb, hhas⟩
        · subst hn; cases hf
        subst hf
        simp only [PtrBlock, Option.some.injEq] at hpb
        subst hpb
        obtain ⟨_, _, gw0, _, _, _, _, _, _, _, _, hgb, hgw0, hgw0_own, _⟩ := hInv.lookup_gz hhas
        have e : gw0 = gw := GzStateInvBase.gzr_witness_unique hgw0 hgw hgb (by rw [hgb]; exact hmode)
        subst e
        exact fun x hx hm => hdo x hx (hgw0_own x hm)
      · exact False.elim hcp)
    (fun owned v m args bb hcp hb => by
      dsimp only [gzfread_contract] at hcp; split at hcp
      · exact hcp.1.2 bb hb
      · exact False.elim hcp)
    (fun owned v m args bb hcp hb => by
      dsimp only [gzfread_contract] at hcp ⊢; split at hcp
      · rename_i b s n f
        exact ⟨b, List.mem_singleton.mpr rfl, hb⟩
      · exact False.elim hcp)
    (fun _ _ _ args m' _ hcp ⟨r, hr⟩ => by
      subst hr; dsimp only [gzfread_contract] at hcp; split at hcp
      · exact ⟨.int .u64 r, by
          show Sem.castVal m' (.typedef "z_size_t" (.int .u64)) (.int .u64 r) = some (.int .u64 r)
          exact ValScalarTyped.castVal_self m' (ty := .typedef "z_size_t" (.int .u64))
            (@Exists.intro (BitVec IntKind.u64.bits) _ r rfl), by simp [gzfread_contract]⟩
      · exact False.elim hcp)
    (gzra_fread_vc h userExt R)

end Zlib.Proof.GzreadApi

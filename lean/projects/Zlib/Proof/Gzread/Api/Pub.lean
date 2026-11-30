import Zlib.Proof.Gzread.Api.Base

/-! # `gzdirect`, `gzgetc`, `gzgetc_`: `ContractSafe` from their body VCs (`Zlib.Proof.GzreadApiPub`)

Each `…_safeOfVC` takes the body VC of the function against `GzraPre` / `GzraPost` (both modes, any annotation)
and W10 (`StreamsApartStrerror`, see `Zlib.Proof.GzreadApiInv`). -/

namespace Zlib.Proof.GzreadApi
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof Zlib.Proof.GzlibCore
set_option maxRecDepth 200000

abbrev gzraRetI32 : Val → Prop := fun rv => ∃ r : BitVec 32, rv = .int .i32 r

theorem gzra_gzdirect_safeOfVC {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {userWrite : BlockSet} {userExt : ExtHandler} (h : InitLibzAllProps prog gEnv m0 os0)
    (hW10 : ∀ v owned m os, ZlibInv prog gEnv m0 os0 v owned m os → StreamsApartStrerror v os)
    {specs : SafeSpecEnv prog zlibPointerConfig (zlibExt userExt)} {cfgS cfgT : AnnConfig}
    (V : vcFnSafeSplit prog zlibPointerConfig specs gzreadTU_fn_gzdirect
      (annotateCStmt cfgS gzreadTU_fn_gzdirect.body) (annotateCStmt cfgT gzreadTU_fn_gzdirect.body)
      (GzraPre prog gEnv m0 os0) (GzraPostR gzraRetI32 prog gEnv m0 os0)) :
    ContractSafe prog gEnv (zlibExt userExt) (ZlibInv prog gEnv m0 os0) userWrite gzdirect_contract :=
  gzra_contractSafe hW10 h.prog_fns_gzdirect rfl ⟨rfl, rfl⟩ h.prog_fnProtos_gzdirect rfl
    (fun q hq => by simp only [gzreadTU_fn_gzdirect, List.mem_cons, List.not_mem_nil, or_false] at hq; subst hq; trivial)
    (erase_annotateCStmt _ _) (erase_annotateCStmt _ _) rfl (fun _ ⟨r, hr⟩ => hr ▸ ⟨r, rfl⟩)
    (fun _ v _ args hcp => by
      dsimp only [gzdirect_contract] at hcp; split at hcp
      · rename_i f; exact ⟨f, [], rfl, hcp⟩
      · exact False.elim hcp)
    (fun _ _ _ args m' _ hcp ⟨r, hr⟩ => by
      subst hr; dsimp only [gzdirect_contract] at hcp; split at hcp
      · exact ⟨.int .i32 r, by
          show Sem.castVal m' (.int .i32) (.int .i32 r) = some (.int .i32 r)
          exact (vst_int (ty := .int .i32) (k := .i32) r).castVal_self m', by simp [gzdirect_contract]⟩
      · exact False.elim hcp) (fun m os args h1 h2 hp => V m os args h1 h2 hp.1)

theorem gzra_gzgetc_safeOfVC {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {userWrite : BlockSet} {userExt : ExtHandler} (h : InitLibzAllProps prog gEnv m0 os0)
    (hW10 : ∀ v owned m os, ZlibInv prog gEnv m0 os0 v owned m os → StreamsApartStrerror v os)
    {specs : SafeSpecEnv prog zlibPointerConfig (zlibExt userExt)} {cfgS cfgT : AnnConfig}
    (V : vcFnSafeSplit prog zlibPointerConfig specs gzreadTU_fn_gzgetc
      (annotateCStmt cfgS gzreadTU_fn_gzgetc.body) (annotateCStmt cfgT gzreadTU_fn_gzgetc.body)
      (GzraPreR prog gEnv m0 os0) (GzraPostR gzraRetI32 prog gEnv m0 os0)) :
    ContractSafe prog gEnv (zlibExt userExt) (ZlibInv prog gEnv m0 os0) userWrite gzgetc_contract :=
  gzra_contractSafe hW10 h.prog_fns_gzgetc rfl ⟨rfl, rfl⟩ h.prog_fnProtos_gzgetc rfl
    (fun q hq => by simp only [gzreadTU_fn_gzgetc, List.mem_cons, List.not_mem_nil, or_false] at hq; subst hq; trivial)
    (erase_annotateCStmt _ _) (erase_annotateCStmt _ _) rfl (fun _ ⟨r, hr⟩ => hr ▸ ⟨r, rfl⟩)
    (fun _ v _ args hcp => by
      dsimp only [gzgetc_contract] at hcp; split at hcp
      · rename_i f; exact ⟨f, [], rfl, hcp⟩
      · exact False.elim hcp)
    (fun _ _ _ args m' _ hcp ⟨r, hr⟩ => by
      subst hr; dsimp only [gzgetc_contract] at hcp; split at hcp
      · exact ⟨.int .i32 r, by
          show Sem.castVal m' (.int .i32) (.int .i32 r) = some (.int .i32 r)
          exact (vst_int (ty := .int .i32) (k := .i32) r).castVal_self m', by simp [gzgetc_contract]⟩
      · exact False.elim hcp) V

theorem gzra_gzgetc__safeOfVC {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {userWrite : BlockSet} {userExt : ExtHandler} (h : InitLibzAllProps prog gEnv m0 os0)
    (hW10 : ∀ v owned m os, ZlibInv prog gEnv m0 os0 v owned m os → StreamsApartStrerror v os)
    {specs : SafeSpecEnv prog zlibPointerConfig (zlibExt userExt)} {cfgS cfgT : AnnConfig}
    (V : vcFnSafeSplit prog zlibPointerConfig specs gzreadTU_fn_gzgetc_
      (annotateCStmt cfgS gzreadTU_fn_gzgetc_.body) (annotateCStmt cfgT gzreadTU_fn_gzgetc_.body)
      (GzraPreR prog gEnv m0 os0) (GzraPostR gzraRetI32 prog gEnv m0 os0)) :
    ContractSafe prog gEnv (zlibExt userExt) (ZlibInv prog gEnv m0 os0) userWrite gzgetc__contract :=
  gzra_contractSafe hW10 h.prog_fns_gzgetc_ rfl ⟨rfl, rfl⟩ h.prog_fnProtos_gzgetc_ rfl
    (fun q hq => by simp only [gzreadTU_fn_gzgetc_, List.mem_cons, List.not_mem_nil, or_false] at hq; subst hq; trivial)
    (erase_annotateCStmt _ _) (erase_annotateCStmt _ _) rfl (fun _ ⟨r, hr⟩ => hr ▸ ⟨r, rfl⟩)
    (fun _ v _ args hcp => by
      dsimp only [gzgetc__contract] at hcp; split at hcp
      · rename_i f; exact ⟨f, [], rfl, hcp⟩
      · exact False.elim hcp)
    (fun _ _ _ args m' _ hcp ⟨r, hr⟩ => by
      subst hr; dsimp only [gzgetc__contract] at hcp; split at hcp
      · exact ⟨.int .i32 r, by
          show Sem.castVal m' (.int .i32) (.int .i32 r) = some (.int .i32 r)
          exact (vst_int (ty := .int .i32) (k := .i32) r).castVal_self m', by simp [gzgetc__contract]⟩
      · exact False.elim hcp) V

end Zlib.Proof.GzreadApi

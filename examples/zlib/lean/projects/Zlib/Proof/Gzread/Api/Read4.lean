import Zlib.Proof.Gzread.Api.Read3

/-! # `gzread`: the body VC and `ContractSafe` from the named tails (`Zlib.Proof.GzreadApiRead4`)

`gzra_gzread_safeT h userExt hW10 R HLS HLT HZS HZT`: `ContractSafe` of `gzread` from the closed `gz_read` spec `R`,
W10, and the two named continuations `GzraReadLenErrHyp` (`(int)len < 0` block) and `GzraReadZeroHyp`
(`if (len == 0) …; return (int)len;`), each in both modes. -/

namespace Zlib.Proof.GzreadApi
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof Zlib.Proof.GzlibCore Zlib.Proof.GzreadRd
  Zlib.Proof.GzreadPub
set_option maxRecDepth 200000

theorem gzra_safeFacts {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {fn : FnDef}
    {Pre : Mem → OSState → List Val → Prop} {Post : Mem → OSState → List Val → Val → Mem → OSState → Prop}
    (F : FrozenCallSafeSpec prog cfg ext fn Pre Post) :
    ∀ m os args, Pre m os args → F.spec.pre m os args ∧ ∀ rv m' os', F.spec.post m os args rv m' os' →
      Post m os args rv m' os' := fun m os args hp =>
  ⟨by rw [F.pre_eq]; exact hp, fun rv m' os' hpo => by
    have hpo' : F.spec.post m os args rv m' os' := hpo
    rw [F.post_eq] at hpo'; exact hpo'⟩

/-- Callees of `gzread`. -/
noncomputable def gzraReadSpecs {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (R : FrozenCallSafeSpec prog zlibPointerConfig (zlibExt userExt) gzreadTU_fn_gz_read
      (GzReadPre prog gEnv m0 os0) (FrozenGzReadPostCohSH prog gEnv m0 os0)) :
    SafeSpecEnv prog zlibPointerConfig (zlibExt userExt)
  | "gz_error" => some (gz_errorCoreSpec h userExt).toSafeSpec.spec
  | "gz_read" => some R.spec
  | "strerror" => some (strerrorSpec h.prog_fns_strerror
      fun _ _ _ _ => by simp [zlibExt, isStdLibcSym, stdLibcProtos]).toSafeSpec
  | _ => none

theorem gzra_read_vc {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (R : FrozenCallSafeSpec prog zlibPointerConfig (zlibExt userExt) gzreadTU_fn_gz_read
      (GzReadPre prog gEnv m0 os0) (FrozenGzReadPostCohSH prog gEnv m0 os0))
    (HLS : GzraReadLenErrHyp prog gEnv m0 os0 false (gzraReadSpecs h userExt R).toContracts)
    (HLT : GzraReadLenErrHyp prog gEnv m0 os0 true (gzraReadSpecs h userExt R).toTermSpecs.toContracts)
    (HZS : GzraReadZeroHyp prog gEnv m0 os0 false (gzraReadSpecs h userExt R).toContracts)
    (HZT : GzraReadZeroHyp prog gEnv m0 os0 true (gzraReadSpecs h userExt R).toTermSpecs.toContracts) :
    vcFnSafeSplit prog zlibPointerConfig (gzraReadSpecs h userExt R) gzreadTU_fn_gzread
      (annotateCStmt {} gzreadTU_fn_gzread.body) (annotateCStmt {} gzreadTU_fn_gzread.body)
      (GzraPreWX (GzraReadExtra prog gEnv) 0 prog gEnv m0 os0) (GzraPostWR gzraRetI32W 0 1 prog gEnv m0 os0) := by
  intro m os args hty _ hpre
  obtain ⟨file, buf, len, rfl, -⟩ := hpre.2.1
  have hbufT : ValScalarTyped gzraVoidpTy buf :=
    hty ({ name := "buf", ty := gzraVoidpTy }, buf) (by simp [gzreadTU_fn_gzread])
  have FE := gzra_safeFacts (gz_errorCoreSpec h userExt).toSafeSpec
  have FR := gzra_safeFacts R
  refine ⟨fun _ => ?_, fun hbud => ?_⟩
  · show vcStmtGen false prog zlibPointerConfig (gzraReadSpecs h userExt R).toContracts
      (prog.fnStatics gzreadTU_fn_gzread.name ++ prog.globalEnv) gzreadTU_fn_gzread.retTy _
      (fnEntryState gzreadTU_fn_gzread m os [file, buf, .int .u32 len]) _
    rw [show prog.fnStatics gzreadTU_fn_gzread.name = [] from h.prog_fnStatics_gzread, List.nil_append,
      h.base.globalEnv_eq]
    exact gzra_read_body h rfl (gz_errorCoreSpec h userExt).sym_eq (gz_errorCoreSpec h userExt).retTy_eq
      (gz_errorCoreSpec h userExt).paramTys_eq (gz_errorCoreSpec h userExt).variadic_eq
      (fun m1 os1 args _ hp => FE m1 os1 args hp)
      (gzra_read_tail h rfl R.sym_eq R.retTy_eq R.paramTys_eq R.variadic_eq (fun m1 os1 args _ hp => FR m1 os1 args hp)
        HLS HZS) hpre hbufT (fun h => absurd h (by decide))
  · show vcStmtGen true prog zlibPointerConfig (gzraReadSpecs h userExt R).toTermSpecs.toContracts
      (prog.fnStatics gzreadTU_fn_gzread.name ++ prog.globalEnv) gzreadTU_fn_gzread.retTy _
      (fnEntryState gzreadTU_fn_gzread m os [file, buf, .int .u32 len]) _
    rw [show prog.fnStatics gzreadTU_fn_gzread.name = [] from h.prog_fnStatics_gzread, List.nil_append,
      h.base.globalEnv_eq]
    exact gzra_read_body h (cE := (gz_errorCoreSpec h userExt).toSafeSpec.spec.toTermSpec.toCallContract) rfl
      (gz_errorCoreSpec h userExt).sym_eq (gz_errorCoreSpec h userExt).retTy_eq
      (gz_errorCoreSpec h userExt).paramTys_eq (gz_errorCoreSpec h userExt).variadic_eq
      (fun m1 os1 args hb hp => ⟨⟨hb rfl, (FE m1 os1 args hp).1⟩, (FE m1 os1 args hp).2⟩)
      (gzra_read_tail h (cR := R.spec.toTermSpec.toCallContract) rfl R.sym_eq R.retTy_eq R.paramTys_eq R.variadic_eq
        (fun m1 os1 args hb hp => ⟨⟨hb rfl, (FR m1 os1 args hp).1⟩, (FR m1 os1 args hp).2⟩) HLT HZT)
      hpre hbufT (fun _ => hbud)

/-- `gzread` is safe, from the closed `gz_read` spec, W10 and the two named tails (both modes). -/
theorem gzra_gzread_safeT {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {userWrite : BlockSet} {userExt : ExtHandler} (h : InitLibzAllProps prog gEnv m0 os0)
    (hW10 : ∀ v owned m os, ZlibInv prog gEnv m0 os0 v owned m os → StreamsApartStrerror v os)
    (R : FrozenCallSafeSpec prog zlibPointerConfig (zlibExt userExt) gzreadTU_fn_gz_read
      (GzReadPre prog gEnv m0 os0) (FrozenGzReadPostCohSH prog gEnv m0 os0))
    (HLS : GzraReadLenErrHyp prog gEnv m0 os0 false (gzraReadSpecs h userExt R).toContracts)
    (HLT : GzraReadLenErrHyp prog gEnv m0 os0 true (gzraReadSpecs h userExt R).toTermSpecs.toContracts)
    (HZS : GzraReadZeroHyp prog gEnv m0 os0 false (gzraReadSpecs h userExt R).toContracts)
    (HZT : GzraReadZeroHyp prog gEnv m0 os0 true (gzraReadSpecs h userExt R).toTermSpecs.toContracts) :
    ContractSafe prog gEnv (zlibExt userExt) (ZlibInv prog gEnv m0 os0) userWrite gzread_contract := by
  refine gzra_safe_of_bodyWX (fi := 0) (bi := 1) hW10 h.prog_fns_gzread rfl ⟨rfl, rfl⟩ h.prog_fnProtos_gzread rfl
    (fun q hq => by
      simp only [gzreadTU_fn_gzread, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl <;> trivial)
    (erase_annotateCStmt _ _) (erase_annotateCStmt _ _) rfl (fun _ _ ⟨r, hr⟩ => hr ▸ ⟨r, rfl⟩)
    (by simp [gzread_contract, gzreadTU_fn_gzread, CTy.unqual])
    (fun _ v _ args hcp => by
      dsimp only [gzread_contract] at hcp; split at hcp
      · rename_i f _ _; exact ⟨f, rfl, hcp.1.1⟩
      · exact False.elim hcp)
    (fun v owned m os args hInv hcp hdis => by
      dsimp only [gzread_contract] at hcp; split at hcp
      · rename_i f b l
        refine ⟨f, b, l, rfl, hcp.2, hdis b (by simp), fun gw hf hgw hmode => ?_, gzra_errnoOk_of_inv hInv⟩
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
      dsimp only [gzread_contract] at hcp; split at hcp
      · exact hcp.1.2 bb hb
      · exact False.elim hcp)
    (fun owned v m args bb hcp hb => by
      dsimp only [gzread_contract] at hcp ⊢; split at hcp
      · rename_i f b l
        exact ⟨b, List.mem_singleton.mpr rfl, hb⟩
      · exact False.elim hcp)
    (fun _ _ _ args m' _ hcp ⟨r, hr⟩ => by
      subst hr; dsimp only [gzread_contract] at hcp; split at hcp
      · exact ⟨.int .i32 r, by
          show Sem.castVal m' (.int .i32) (.int .i32 r) = some (.int .i32 r)
          exact (vst_int (ty := .int .i32) (k := .i32) r).castVal_self m', by simp [gzread_contract]⟩
      · exact False.elim hcp)
    (gzra_read_vc h userExt R HLS HLT HZS HZT)

end Zlib.Proof.GzreadApi

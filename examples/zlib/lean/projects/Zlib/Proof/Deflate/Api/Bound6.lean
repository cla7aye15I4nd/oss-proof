import Zlib.Proof.Deflate.Api.Bound5
import Zlib.Proof.Deflate.Api.BoundSafe

/-!
# `deflateBound_z_safe` and `deflateBound_safe` (`Zlib.Proof.DeflateApiBound6`)
-/

namespace Zlib.Proof.DeflateApi

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate Zlib.Proof

set_option maxRecDepth 200000
set_option maxHeartbeats 800000

theorem bzSwitchSeg_proof {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) : BzSwitchSeg h userExt :=
  bzSwitchSeg_of h userExt (bzTailSeg_proof h userExt) (bzGzSeg_proof h userExt)

/-- End-to-end public API safety (`ContractSafe`) for `Zlib.Deflate.deflateBound_z_contract`. -/
theorem deflateBound_z_safe {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {userWrite : BlockSet} {userExt : ExtHandler}
    (h : InitLibzAllProps prog gEnv m0 os0) :
    Zlib.Spec.ContractSafe prog gEnv (Zlib.Spec.zlibExt userExt)
      (ZlibInv prog gEnv m0 os0) userWrite Zlib.Deflate.deflateBound_z_contract :=
  deflateBound_z_safe_of h (bzSwitchSeg_proof h userExt)

noncomputable def dbSpecs {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) :
    SpecEnv prog zlibPointerConfig (zlibExt userExt) :=
  Zlib.Proof.SpecEnv.insert (SpecEnv.empty prog zlibPointerConfig (zlibExt userExt))
    (deflateBoundZSpec h userExt (bzSwitchSeg_proof h userExt)).spec

def deflateBoundAnn : AnnStmt := annotateCStmt {} deflateTU_fn_deflateBound.body

theorem deflateBoundAnn_erase : deflateBoundAnn.erase = deflateTU_fn_deflateBound.body :=
  erase_annotateCStmt {} deflateTU_fn_deflateBound.body

theorem deflateBound_vcFn {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) :
    vcFn prog zlibPointerConfig (dbSpecs h userExt)
      deflateTU_fn_deflateBound deflateBoundAnn
      (DeflateBoundZPre prog gEnv m0 os0)
      (fun m os _ rv m' os' =>
        MemBlocksUnchanged m m' ∧ os' = os ∧ LibGlobalsOk prog gEnv m0 os0 m' os' ∧
        ∃ r : BitVec 64, rv = .int .u64 r) := by
  let fbz := deflateBoundZSpec h userExt (bzSwitchSeg_proof h userExt)
  have hsym : fbz.spec.sym = "deflateBound_z" := fbz.sym_eq
  have hctr : (dbSpecs h userExt).toContracts "deflateBound_z" = some fbz.spec.toCallContract := by
    dsimp only [dbSpecs]; rw [SpecEnv.toContracts_apply, ← hsym, Zlib.Proof.SpecEnv.insert_self]; rfl
  have hgz : gEnv.lookup "deflateBound_z" = none := h.base.gEnv_lookup_none "deflateBound_z" (by decide)
  have hec : Sem.enumConst? prog.tags "deflateBound_z" = none := by
    rw [h.prog_tags_eq]; exact enumConst_none_of_not_mem (by decide)
  rw [vcFn_nonVoid rfl rfl rfl]
  rintro m os _ _ _ hpre
  have hlib := hpre.1
  have hpre' := hpre
  obtain ⟨_, strmPtr, sl, rfl, hor⟩ := hpre
  have hs8 : sizeofTy prog.tags (.typedef "z_size_t" (.int .u64)) = 8 := by
    rw [← sizeofTy_unqual]; simp only [CTy.unqual, sizeofTy_int]; rfl
  have ha8 : alignofTy prog.tags (.typedef "z_size_t" (.int .u64)) = 8 := by
    rw [← alignofTy_unqual]; simp only [CTy.unqual, alignofTy_int]; rfl
  dsimp only [deflateTU_fn_deflateBound, deflateBoundAnn, annotateCStmt, annotateCStmtAux,
    annotateCStmtListAux, fnEntryState, fnEntryPost,
    List.zip, List.zipWith, List.reverse, List.reverseAux, List.map]
  vc_zlib_env h
  simp only [List.contains_nil, Bool.false_eq_true, ↓reduceIte]
  dapi_steps
  simp only [hgz, hec, h.prog_fnProtos_deflateBound_z]
  change match (dbSpecs h userExt).toContracts "deflateBound_z" with | none => False | some spec => _
  rw [hctr]; dsimp only [CallSpec.toCallContract]
  refine ⟨fbz.sym_eq.symm, fbz.retTy_eq.symm, by rw [fbz.paramTys_eq]; rfl, fbz.variadic_eq.symm, ?_⟩
  dapi_steps
  rw [fbz.paramTys_eq, fbz.variadic_eq]
  rcases hor with rfl | ⟨sb, soff, _, _, rfl, _⟩
  all_goals (simp only [Sem.coerceCallArgs, Sem.castVal, CTy.unqual, CTy.isVoid, CTy.intKind?,
    IntKind.signed, Sem.ofIntCast, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true,
    List.length_cons, List.length_nil, bind, Option.bind, guard, Pure.pure, deflateTU_fn_deflateBound_z,
    List.zip, List.zipWith, List.mapM, List.mapM.loop, List.reverse, List.reverseAux, List.map,
    BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.setWidth_eq])
  all_goals (rw [fbz.pre_eq]; vc_conj; refine ⟨hpre', ?_⟩)
  all_goals (intro rv m' os' hpo; rw [fbz.post_eq] at hpo; obtain ⟨hmu, rfl, r, rfl⟩ := hpo)
  all_goals (have hlib' := LibGlobalsOk.congr_blocks hmu.2 hlib)
  all_goals (simp only [hs8, ha8, ptrDiffLimit_val])
  all_goals (iterate 6 (all_goals (try vc_conj); all_goals (try dapi_steps); all_goals (try vc_br)))
  all_goals (first | exact ⟨hmu, rfl, hlib', _, rfl⟩ | exact ⟨⟨by decide, by decide⟩, hmu, rfl, hlib', _, rfl⟩ | exact ⟨hmu, hlib', _, rfl⟩ | exact ⟨⟨by decide, by decide⟩, hmu, hlib', _, rfl⟩)

noncomputable def deflateBoundSpec {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) :
    FrozenCallSpec prog zlibPointerConfig (zlibExt userExt)
      deflateTU_fn_deflateBound
      (DeflateBoundZPre prog gEnv m0 os0)
      (fun m os _ rv m' os' => MemBlocksUnchanged m m' ∧ os' = os ∧ ∃ r : BitVec 64, rv = .int .u64 r) :=
  FrozenCallSpec.adapt
    (FrozenCallSpec.of_vcFn_ro_lib (dbSpecs h userExt)
      deflateTU_fn_deflateBound deflateBoundAnn
      (DeflateBoundZPre prog gEnv m0 os0) (fun _ _ rv => ∃ r : BitVec 64, rv = .int .u64 r)
      h.prog_fns_deflateBound deflateBoundAnn_erase
      (fun p hp => by simp [deflateTU_fn_deflateBound] at hp; rcases hp with rfl | rfl <;> rfl)
      (Or.inl rfl)
      deflateBoundZPre_mono
      (fun hp => hp.1)
      (fun _ _ hr => hr)
      (deflateBound_vcFn h userExt))
    (fun _ _ _ hp => hp)
    (fun _ _ _ _ _ _ _ ⟨hmu, hos, _, hr⟩ => ⟨hmu, hos, hr⟩)
    deflateBoundZPre_mono
    (fun _ _ ⟨hmu, _, _⟩ => ⟨hmu.1, fun b _ blk hb _ => (hmu.2 b).trans hb,
      fun b blk hb hk => ⟨blk, (hmu.2 b).trans hb, hk⟩⟩)
    (fun hslot _ _ ⟨hmu, hos, hr⟩ => ⟨hslot.drop_memBlocksUnchanged hmu, hos, hr⟩)

/-- End-to-end public API safety (`ContractSafe`) for `Zlib.Deflate.deflateBound_contract`. -/
theorem deflateBound_safe {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {userWrite : BlockSet} {userExt : ExtHandler}
    (h : InitLibzAllProps prog gEnv m0 os0) :
    Zlib.Spec.ContractSafe prog gEnv (Zlib.Spec.zlibExt userExt)
      (ZlibInv prog gEnv m0 os0) userWrite Zlib.Deflate.deflateBound_contract := by
  refine (deflateBoundSpec h userExt).to_contractSafe_ro
    h.prog_fns_deflateBound rfl ⟨rfl, rfl⟩ h.prog_fnProtos_deflateBound rfl
    (fun p hp => by simp [deflateTU_fn_deflateBound] at hp; rcases hp with rfl | rfl <;> simp [IsSimpleParamTy, CTy.unqual])
    (by
      rintro owned v m os _ _ cv m' ⟨_, strm, sl, rfl, _⟩ ⟨r, rfl⟩ hcv
      have hc : Sem.castVal m' (.typedef "uLong" (.int .u64)) (.int .u64 r) = some (.int .u64 r) := by
        rw [castVal_unqual]; exact C99.Proof.castVal_int_self _ _ _
      have : cv = .int .u64 r := Option.some.inj (hcv.symm.trans hc)
      subst this
      simp [Zlib.Deflate.deflateBound_contract])
    (by
      rintro m' _ ret ⟨r, rfl⟩
      refine ⟨.int .u64 r, ?_⟩
      show Sem.castVal m' (.typedef "uLong" (.int .u64)) (.int .u64 r) = some (.int .u64 r)
      rw [castVal_unqual]; exact C99.Proof.castVal_int_self _ _ _)
    (fun v owned m os args hInv hcp hawt => by
      obtain ⟨strm, sl, rfl, _, ⟨slBv, rfl⟩⟩ := argsWellTyped_2 hawt
      rcases hcp with ⟨hsa, hrest⟩
      refine ⟨hInv.toLibGlobalsOk, strm, slBv, rfl, ?_⟩
      rcases hsa with rfl | ⟨⟨sb, rfl⟩, ⟨sb', hpb, hhas⟩, htc, _⟩
      · exact Or.inl rfl
      · simp only [PtrBlock, Option.some.injEq] at hpb; subst hpb
        obtain ⟨dw, hdw, _, _, _⟩ := ZlibInv.lookup_deflate hInv hhas
        rcases hdw.1 with ⟨_, _, _, _, _, _, _, _, _, _, ⟨hd, hgz, _⟩, _⟩
        rcases hrest with hbad | hall
        · cases hbad
        have hready := hall _ hdw.1.2.2.1 hd hgz
        refine Or.inr ⟨sb, 0, dw, hd, rfl, htc, hdw, hgz, ?_⟩
        rcases hready with rfl | ⟨htc_h, _, _, _, _, hcrc, ⟨ep, elen, h1, h2, h3⟩, ⟨np, n1, n2, _⟩, ⟨cp, c1, c2, _⟩⟩
        · exact Or.inl rfl
        · refine Or.inr ⟨htc_h, hcrc, ⟨ep, elen, h1, h2, ?_⟩, ⟨np, n1, n2⟩, ⟨cp, c1, c2⟩⟩
          rcases h3 with rfl | ⟨⟨eb, eoff, _, rfl, _⟩, _⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨eb, eoff, rfl⟩)

end Zlib.Proof.DeflateApi

import Zlib.Proof.Deflate.Api.Bound1

/-!
# `deflateBound_z` `FrozenCallSpec` and `ContractSafe` lift (`Zlib.Proof.DeflateApiBoundSafe`)

The `switch` segment is the explicit hypothesis `BzSwitchSeg h userExt`.
-/

namespace Zlib.Proof.DeflateApi

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate Zlib.Proof

set_option maxRecDepth 200000
set_option maxHeartbeats 800000

theorem deflateBoundZPre_mono {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m_clean m : Mem} {os : OSState} {args : List Val} {bs : List BlockId}
    (hslot : StackSlotExt bs m_clean m)
    (hp : DeflateBoundZPre prog gEnv m0 os0 m_clean os args) :
    DeflateBoundZPre prog gEnv m0 os0 m os args := by
  rcases hp with ⟨hlib, sp, sl, rfl, hor⟩
  refine ⟨hslot.libGlobalsOk hlib, sp, sl, rfl, hor.imp id fun ⟨sb, so, dw, hd, h1, htc, hdw, hgz, hhd⟩ => ?_⟩
  subst h1
  have hsb : ∃ sblk, m_clean.blocks sb = some sblk := by
    rcases htc with ⟨_, _, sblk, hpt, hsb, _⟩; cases hpt; exact ⟨sblk, hsb⟩
  obtain ⟨stblk, hstb, _⟩ := DeflateStateInv.owned_heap hdw dw.stBid (by simp [DeflateWitness.ownedList])
  exact ⟨sb, so, dw, hd, rfl, TypedCell.slot hslot htc, DeflateStateInv.slot hslot hsb hdw,
    (readField?_congr_block prog.tags (hslot.agree dw.stBid (hslot.not_mem_of_some hstb))).trans hgz,
    BoundHeadOk.blocks (fun b hs => by
      obtain ⟨blk, hblk⟩ := Option.isSome_iff_exists.mp hs
      exact hslot.agree b (hslot.not_mem_of_some hblk)) hhd⟩

noncomputable def deflateBoundZSpec {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) (hsw : BzSwitchSeg h userExt) :
    FrozenCallSpec prog zlibPointerConfig (zlibExt userExt)
      deflateTU_fn_deflateBound_z
      (DeflateBoundZPre prog gEnv m0 os0)
      (fun m os _ rv m' os' => MemBlocksUnchanged m m' ∧ os' = os ∧ ∃ r : BitVec 64, rv = .int .u64 r) :=
  FrozenCallSpec.adapt
    (FrozenCallSpec.of_vcFn_ro_lib (chkSpecs h userExt)
      deflateTU_fn_deflateBound_z deflateBoundZAnn
      (DeflateBoundZPre prog gEnv m0 os0) (fun _ _ rv => ∃ r : BitVec 64, rv = .int .u64 r)
      h.prog_fns_deflateBound_z deflateBoundZAnn_erase
      (fun p hp => by simp [deflateTU_fn_deflateBound_z] at hp; rcases hp with rfl | rfl <;> rfl)
      (Or.inl rfl)
      deflateBoundZPre_mono
      (fun hp => hp.1)
      (fun _ _ hr => hr)
      (deflateBoundZ_vcFn h userExt hsw))
    (fun _ _ _ hp => hp)
    (fun _ _ _ _ _ _ _ ⟨hmu, hos, _, hr⟩ => ⟨hmu, hos, hr⟩)
    deflateBoundZPre_mono
    (fun _ _ ⟨hmu, _, _⟩ => ⟨hmu.1, fun b _ blk hb _ => (hmu.2 b).trans hb,
      fun b blk hb hk => ⟨blk, (hmu.2 b).trans hb, hk⟩⟩)
    (fun hslot _ _ ⟨hmu, hos, hr⟩ => ⟨hslot.drop_memBlocksUnchanged hmu, hos, hr⟩)

/-- `ContractSafe` for `deflateBound_z`, given the remaining `switch` segment `BzSwitchSeg`. -/
theorem deflateBound_z_safe_of {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {userWrite : BlockSet} {userExt : ExtHandler}
    (h : InitLibzAllProps prog gEnv m0 os0) (hsw : BzSwitchSeg h userExt) :
    Zlib.Spec.ContractSafe prog gEnv (Zlib.Spec.zlibExt userExt)
      (ZlibInv prog gEnv m0 os0) userWrite Zlib.Deflate.deflateBound_z_contract := by
  refine (deflateBoundZSpec h userExt hsw).to_contractSafe_ro
    h.prog_fns_deflateBound_z rfl ⟨rfl, rfl⟩ h.prog_fnProtos_deflateBound_z rfl
    (fun p hp => by simp [deflateTU_fn_deflateBound_z] at hp; rcases hp with rfl | rfl <;> simp [IsSimpleParamTy, CTy.unqual])
    (by
      rintro owned v m os _ _ cv m' ⟨_, strm, sl, rfl, _⟩ ⟨r, rfl⟩ hcv
      have hc : Sem.castVal m' (.typedef "z_size_t" (.int .u64)) (.int .u64 r) = some (.int .u64 r) := by
        rw [castVal_unqual]; exact C99.Proof.castVal_int_self _ _ _
      have : cv = .int .u64 r := Option.some.inj (hcv.symm.trans hc)
      subst this
      simp [Zlib.Deflate.deflateBound_z_contract])
    (by
      rintro m' _ ret ⟨r, rfl⟩
      refine ⟨.int .u64 r, ?_⟩
      show Sem.castVal m' (.typedef "z_size_t" (.int .u64)) (.int .u64 r) = some (.int .u64 r)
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

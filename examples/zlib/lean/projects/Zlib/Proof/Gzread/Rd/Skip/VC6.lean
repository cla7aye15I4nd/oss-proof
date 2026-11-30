import Zlib.Proof.Gzread.Rd.Skip.VC5

/-! # `gz_skip`: the one-iteration obligations in both modes and the coherent spec, with the `eof` arm as
the only remaining hypothesis (`Zlib.Proof.GzreadRdSkipVC6`) -/

namespace Zlib.Proof.GzreadRd
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof Zlib.Proof.GzlibCore
set_option maxRecDepth 200000

/-- What `gz_skip` needs of its callee contracts in mode `strict`. -/
structure GzrdSkipCallees (strict : Bool) (prog : Prog) (contracts : ContractEnv) (gEnv : Env) (m0 : Mem)
    (os0 : OSState) : Prop where
  have_c : ∃ c1, contracts "gz_skip_have" = some c1 ∧ c1.sym = "gz_skip_have" ∧ c1.retTy = .void ∧
    c1.paramTys = gzreadTU_fn_gz_skip_have.params.map (·.ty) ∧ c1.variadic = false ∧
    ∀ m1 os1 args, (strict = true → os1.readBudget.isSome = true) → GzSkipHavePre prog gEnv m0 os0 m1 os1 args →
      c1.pre m1 os1 args ∧ ∀ rv m2 os2, c1.post m1 os1 args rv m2 os2 →
        GzrdSkipHavePostV prog gEnv m0 os0 m1 os1 args rv m2 os2
  fetch_c : ∃ c2, contracts "gz_fetch" = some c2 ∧ c2.sym = "gz_fetch" ∧ c2.retTy = .int .i32 ∧
    c2.paramTys = gzreadTU_fn_gz_fetch.params.map (·.ty) ∧ c2.variadic = false ∧
    ∀ m1 os1 args, (strict = true → os1.readBudget.isSome = true) → GzFetchPre prog gEnv m0 os0 m1 os1 args →
      c2.pre m1 os1 args ∧ ∀ rv m2 os2, c2.post m1 os1 args rv m2 os2 →
        Zlib.Proof.Gzread.FrozenGzFetchPostCoh prog gEnv m0 os0 m1 os1 args rv m2 os2

theorem gzrd_skip_iterObl {strict : Bool} {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) {contracts : ContractEnv}
    (CC : GzrdSkipCallees strict prog contracts gEnv m0 os0)
    (HE : GzrdSkipEofArmVC strict prog contracts gEnv m0 os0) :
    GzrdSkipIterObl strict prog contracts gEnv m0 os0 := by
  intro m os gw hpre hbud0 n m1 os1 hc hn
  obtain ⟨gwX, hargs, hstX, _⟩ := hpre
  obtain ⟨_, _, gwP, gw1, hregs, hstP, I, skip1, hsk, hpos⟩ := hc
  simp only [gzrdSkipRegs, List.cons.injEq, Prod.mk.injEq, Val.ptr.injEq, and_true, true_and] at hregs
  simp only [List.cons.injEq, Val.ptr.injEq, and_true] at hargs
  have e := GzStateInvBase.gzr_witness_unique hstP.2.1 hstX.2.1 (hregs.symm.trans hargs) hstP.2.2.1
  subst e
  have hgP : gwP.gzBid = gw.gzBid := hregs.symm
  have hgz1 : gw1.gzBid = gwP.gzBid := I.2.1.1.2.2.1
  obtain ⟨c1, hc1, hsym1, hret1, hpt1, hva1, HC1⟩ := CC.have_c
  obtain ⟨c2, hc2, hsym2, hret2, hpt2, hva2, HC2⟩ := CC.fetch_c
  have hbud1 : strict = true → os1.readBudget.isSome = true := fun hs => I.2.2.2.2.1 (hbud0 hs)
  rw [← hgP]
  exact gzrd_skip_iter h hc1 hsym1 hret1 hpt1 hva1 (HC1 m1 os1 _ hbud1) hc2 hsym2 hret2 hpt2 hva2
    (HC2 m1 os1 _ hbud1) HE hstP I hgz1 hsk hpos (fun hs => by rw [hn hs, ← hgP]; rfl) hbud1

theorem gzrd_skipCallees_safe {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (F : FrozenCallSafeSpec prog zlibPointerConfig (zlibExt userExt) gzreadTU_fn_gz_fetch
      (GzFetchPre prog gEnv m0 os0) (Zlib.Proof.Gzread.FrozenGzFetchPostCoh prog gEnv m0 os0)) :
    GzrdSkipCallees false prog (gzrdSkipSpecs h userExt F).toContracts gEnv m0 os0 where
  have_c := ⟨_, rfl, (gzrdSkipHaveSpecCoh h userExt).sym_eq, (gzrdSkipHaveSpecCoh h userExt).retTy_eq,
    (gzrdSkipHaveSpecCoh h userExt).paramTys_eq, (gzrdSkipHaveSpecCoh h userExt).variadic_eq,
    fun m1 os1 args _ hp => ⟨by
      show (gzrdSkipHaveSpecCoh h userExt).spec.pre m1 os1 args
      rw [(gzrdSkipHaveSpecCoh h userExt).pre_eq]; exact hp, fun rv m2 os2 hpo => by
      have hpo' : (gzrdSkipHaveSpecCoh h userExt).spec.post m1 os1 args rv m2 os2 := hpo
      rw [(gzrdSkipHaveSpecCoh h userExt).post_eq] at hpo'; exact hpo'⟩⟩
  fetch_c := ⟨_, rfl, F.sym_eq, F.retTy_eq, F.paramTys_eq, F.variadic_eq,
    fun m1 os1 args _ hp => ⟨by
      show F.spec.pre m1 os1 args
      rw [F.pre_eq]; exact hp, fun rv m2 os2 hpo => by
      have hpo' : F.spec.post m1 os1 args rv m2 os2 := hpo
      rw [F.post_eq] at hpo'; exact hpo'⟩⟩

theorem gzrd_skipCallees_term {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (F : FrozenCallSafeSpec prog zlibPointerConfig (zlibExt userExt) gzreadTU_fn_gz_fetch
      (GzFetchPre prog gEnv m0 os0) (Zlib.Proof.Gzread.FrozenGzFetchPostCoh prog gEnv m0 os0)) :
    GzrdSkipCallees true prog (gzrdSkipSpecs h userExt F).toTermSpecs.toContracts gEnv m0 os0 where
  have_c := ⟨_, rfl, (gzrdSkipHaveSpecCoh h userExt).sym_eq, (gzrdSkipHaveSpecCoh h userExt).retTy_eq,
    (gzrdSkipHaveSpecCoh h userExt).paramTys_eq, (gzrdSkipHaveSpecCoh h userExt).variadic_eq,
    fun m1 os1 args hb hp => ⟨⟨hb rfl, by
      show (gzrdSkipHaveSpecCoh h userExt).spec.pre m1 os1 args
      rw [(gzrdSkipHaveSpecCoh h userExt).pre_eq]; exact hp⟩, fun rv m2 os2 hpo => by
      have hpo' : (gzrdSkipHaveSpecCoh h userExt).spec.post m1 os1 args rv m2 os2 := hpo
      rw [(gzrdSkipHaveSpecCoh h userExt).post_eq] at hpo'; exact hpo'⟩⟩
  fetch_c := ⟨_, rfl, F.sym_eq, F.retTy_eq, F.paramTys_eq, F.variadic_eq,
    fun m1 os1 args hb hp => ⟨⟨hb rfl, by
      show F.spec.pre m1 os1 args
      rw [F.pre_eq]; exact hp⟩, fun rv m2 os2 hpo => by
      have hpo' : F.spec.post m1 os1 args rv m2 os2 := hpo
      rw [F.post_eq] at hpo'; exact hpo'⟩⟩

/-- `gz_skip` against `FrozenGzSkipPostCoh`; the remaining hypotheses are the `eof` arm in both modes. -/
noncomputable def gzrdSkipSpec {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (F : FrozenCallSafeSpec prog zlibPointerConfig (zlibExt userExt) gzreadTU_fn_gz_fetch
      (GzFetchPre prog gEnv m0 os0) (Zlib.Proof.Gzread.FrozenGzFetchPostCoh prog gEnv m0 os0))
    (ES : GzrdSkipEofArmVC false prog (gzrdSkipSpecs h userExt F).toContracts gEnv m0 os0)
    (ET : GzrdSkipEofArmVC true prog (gzrdSkipSpecs h userExt F).toTermSpecs.toContracts gEnv m0 os0) :
    FrozenCallSafeSpec prog zlibPointerConfig (zlibExt userExt) gzreadTU_fn_gz_skip
      (GzSkipPre prog gEnv m0 os0) (FrozenGzSkipPostCohSz prog gEnv m0 os0) :=
  gzrdSkipSpecCoh h userExt F (gzrd_skip_iterObl h (gzrd_skipCallees_safe h userExt F) ES)
    (gzrd_skip_iterObl h (gzrd_skipCallees_term h userExt F) ET)

end Zlib.Proof.GzreadRd

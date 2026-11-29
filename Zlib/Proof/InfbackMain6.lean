import Zlib.Proof.InfbackMain5

/-!
# `Zlib.Proof.InfbackMain6` — `IbParamPushOK` (parameter push succeeds) and `inflateBack_safe'`
-/

namespace Zlib.Proof.Infback

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Infback Zlib.Proof Zlib.Proof.InfbackInit

set_option maxRecDepth 200000

theorem ibParamPushOK (prog : Prog) : IbParamPushOK prog := by
  intro m args hawt
  obtain ⟨a0, a1, a2, a3, a4, rfl, h0, h1, h2, h3, h4⟩ := argsWellTyped_5 hawt
  let env := prog.fnStatics "inflateBack" ++ prog.globalEnv
  have hr : Refines prog.tags env [] [] ⟨[], [], m, ({ errnoBlk := 0 } : OSState)⟩ env [] m :=
    { env_eq := rfl, blks_eq := rfl, nodup_blks := List.nodup_nil
      disjoint_names := fun _ => Or.inl rfl, nextBlock_le := Nat.le_refl _
      slots_absent := fun _ h => (List.not_mem_nil h).elim
      blocks_agree := fun _ _ => rfl, regs_match := SlotsMatch.nil, stk_match := StkMatch.nil }
  refine pushCallParams_exists_of_scalar prog.tags env [] _ env [] m 0 hr rfl _ ?_
  intro pv hpv
  simp only [infbackTU_fn_inflateBack, List.zip_cons_cons, List.zip_nil_right, List.mem_cons,
    List.not_mem_nil, or_false] at hpv
  rcases hpv with rfl | rfl | rfl | rfl | rfl
  · simpa [ValScalarTyped, Zlib.Spec.ValHasCTy, CTy.unqual, inflateBack_contract] using h0
  · simpa [ValScalarTyped, Zlib.Spec.ValHasCTy, CTy.unqual, inflateBack_contract] using h1
  · simpa [ValScalarTyped, Zlib.Spec.ValHasCTy, CTy.unqual, inflateBack_contract] using h2
  · simpa [ValScalarTyped, Zlib.Spec.ValHasCTy, CTy.unqual, inflateBack_contract] using h3
  · simpa [ValScalarTyped, Zlib.Spec.ValHasCTy, CTy.unqual, inflateBack_contract] using h4

/-- `inflateBack_safe` with the parameter-push obligation discharged. -/
theorem inflateBack_safe' {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {userWrite : BlockSet} {userExt : ExtHandler}
    (h : InitLibzAllProps prog gEnv m0 os0)
    (hcb : ∀ v0 owned0, DisjointSets owned0 userWrite →
      SafeUserCallbacks prog.tags m0 v0 owned0 userWrite userExt)
    (htail : ∀ (ctx : IbCtx) strict, LenTailW ctx strict)
    (hpro : IbPrologueW prog gEnv m0 os0 userWrite userExt) :
    Zlib.Spec.ContractSafe prog gEnv (Zlib.Spec.zlibExt userExt) (ZlibInv prog gEnv m0 os0) userWrite
      Zlib.Infback.inflateBack_contract :=
  inflateBack_safe h hcb htail (ibParamPushOK prog) hpro

end Zlib.Proof.Infback

import Zlib.Proof.GzreadDcIter
import Zlib.Proof.GzreadDcSpec

/-! # `gz_decomp`: the closed spec modulo the loop-head obligation `GzdOblA` (`Zlib.Proof.GzreadDcSpec2`) -/

namespace Zlib.Proof.GzreadDc
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof Zlib.Proof.GzlibCore
  Zlib.Proof.Gzread
set_option maxRecDepth 200000

/-- The iteration context for an entry, in one mode, with the `gzrDecompSpecs` callee contracts. -/
noncomputable def gzdCtxOf {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (A : FrozenCallSafeSpec prog zlibPointerConfig (zlibExt userExt) gzreadTU_fn_gz_avail
      (GzAvailPre prog gEnv m0 os0) (FrozenGzAvailPostE prog gEnv m0 os0))
    (Inf : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) Zlib.Inflate.inflateTU_fn_inflate
      (InflatePre prog gEnv m0 os0) (GzrInflatePostL prog gEnv m0 os0))
    (strict : Bool) (m : Mem) (os : OSState) (gz : BlockId) (had n : Nat) : GzdCtx where
  strict := strict
  prog := prog
  contracts := if strict then (gzrDecompSpecs h userExt A Inf).toTermSpecs.toContracts
    else (gzrDecompSpecs h userExt A Inf).toContracts
  gEnv := gEnv
  inv := if strict then gzdInvT prog gEnv m0 os0 else gzdInvS prog gEnv m0 os0
  meas := if strict then gzdMeas prog.tags else fun _ => 0
  K := gzLoadKBlk (fnEntryPost gzreadTU_fn_gz_decomp (FrozenGzDecompPostCoh prog gEnv m0 os0) m os [.ptr gz 0]) 1
  s0 := gzdS0 gz had m os
  n := n
  gz := gz
  had := had
  cA := if strict then A.spec.toTermSpec.toCallContract else A.spec.toCallContract
  cI := if strict then Inf.spec.toSafeSpec.toTermSpec.toCallContract else Inf.spec.toSafeSpec.toCallContract
  cE := if strict then (gz_errorCoreSpec h userExt).spec.toSafeSpec.toTermSpec.toCallContract
    else (gz_errorCoreSpec h userExt).spec.toSafeSpec.toCallContract

theorem gzd_callees {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (A : FrozenCallSafeSpec prog zlibPointerConfig (zlibExt userExt) gzreadTU_fn_gz_avail
      (GzAvailPre prog gEnv m0 os0) (FrozenGzAvailPostE prog gEnv m0 os0))
    (Inf : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) Zlib.Inflate.inflateTU_fn_inflate
      (InflatePre prog gEnv m0 os0) (GzrInflatePostL prog gEnv m0 os0))
    (strict : Bool) (m : Mem) (os : OSState) (gz : BlockId) (had n : Nat) :
    GzdCallees (gzdCtxOf h userExt A Inf strict m os gz had n) := by
  cases strict
  · exact ⟨rfl, A.sym_eq, A.retTy_eq, A.paramTys_eq, A.variadic_eq, rfl, Inf.sym_eq, Inf.retTy_eq, Inf.paramTys_eq,
      Inf.variadic_eq, rfl, (gz_errorCoreSpec h userExt).sym_eq, (gz_errorCoreSpec h userExt).retTy_eq,
      (gz_errorCoreSpec h userExt).paramTys_eq, (gz_errorCoreSpec h userExt).variadic_eq⟩
  · exact ⟨rfl, A.sym_eq, A.retTy_eq, A.paramTys_eq, A.variadic_eq, rfl, Inf.sym_eq, Inf.retTy_eq, Inf.paramTys_eq,
      Inf.variadic_eq, rfl, (gz_errorCoreSpec h userExt).sym_eq, (gz_errorCoreSpec h userExt).retTy_eq,
      (gz_errorCoreSpec h userExt).paramTys_eq, (gz_errorCoreSpec h userExt).variadic_eq⟩

/-- The remaining semantic obligation in one mode: the loop-head obligation `GzdOblA` from the invariant. -/
def GzdLoopObl {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (A : FrozenCallSafeSpec prog zlibPointerConfig (zlibExt userExt) gzreadTU_fn_gz_avail
      (GzAvailPre prog gEnv m0 os0) (FrozenGzAvailPostE prog gEnv m0 os0))
    (Inf : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) Zlib.Inflate.inflateTU_fn_inflate
      (InflatePre prog gEnv m0 os0) (GzrInflatePostL prog gEnv m0 os0)) (strict : Bool) : Prop :=
  ∀ m os (gw gw' : GzWitness) had ob ooff, GzDecompPre prog gEnv m0 os0 m os [.ptr gw.gzBid 0] →
    os.readBudget.isSome = strict → gw'.gzBid = gw.gzBid → GzdEntry prog gEnv m0 os0 m os gw' had ob ooff →
    ∀ n m1 os1,
      (if strict then gzdInvT prog gEnv m0 os0 (gzdS0 gw.gzBid had m os) n (gzdS0 gw.gzBid had m1 os1)
       else n = 0 ∧ gzdInvS prog gEnv m0 os0 (gzdS0 gw.gzBid had m os) 0 (gzdS0 gw.gzBid had m1 os1)) →
      GzdOblA (gzdCtxOf h userExt A Inf strict m os gw.gzBid had n) m1 os1

theorem gzd_invCore_state {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {gz : BlockId} {had : Nat}
    {m : Mem} {os : OSState} {s : SymState} (hI : GzdInvCore prog gEnv m0 os0 (gzdS0 gz had m os) s) :
    s = gzdS0 gz had s.mem s.os := by
  obtain ⟨_, _, _, _, _, _, _, _, _, hr, hs, _⟩ := hI
  rcases s with ⟨r, stk, m1, os1⟩
  simp only at hr hs
  subst hr hs
  rfl

theorem gzd_iterObl_of {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (A : FrozenCallSafeSpec prog zlibPointerConfig (zlibExt userExt) gzreadTU_fn_gz_avail
      (GzAvailPre prog gEnv m0 os0) (FrozenGzAvailPostE prog gEnv m0 os0))
    (Inf : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) Zlib.Inflate.inflateTU_fn_inflate
      (InflatePre prog gEnv m0 os0) (GzrInflatePostL prog gEnv m0 os0)) (strict : Bool)
    (O : GzdLoopObl h userExt A Inf strict) :
    GzdIterObl (prog := prog) (gEnv := gEnv) (m0 := m0) (os0 := os0) (gzrDecompSpecs h userExt A Inf) strict := by
  intro m os gw gw' had ob ooff hp hb hg hE n s1 hinv
  have hhad : had < 2 ^ 32 := hE.2.2.2.2.2.2.1
  cases strict
  · have hs1 := gzd_invCore_state hinv.2
    rw [hs1] at hinv ⊢
    exact gzd_iter_of (gzdCtxOf h userExt A Inf false m os gw.gzBid had n)
      (gzd_callees h userExt A Inf false m os gw.gzBid had n) h hhad
      (O m os gw gw' had ob ooff hp hb hg hE n s1.mem s1.os hinv)
  · have hs1 := gzd_invCore_state hinv.1
    rw [hs1] at hinv ⊢
    exact gzd_iter_of (gzdCtxOf h userExt A Inf true m os gw.gzBid had n)
      (gzd_callees h userExt A Inf true m os gw.gzBid had n) h hhad
      (O m os gw gw' had ob ooff hp hb hg hE n s1.mem s1.os hinv)

/-- `gz_decomp` against the coherent post, modulo the loop-head obligations in both modes. -/
noncomputable def gzdDecompSpecCohL {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (A : FrozenCallSafeSpec prog zlibPointerConfig (zlibExt userExt) gzreadTU_fn_gz_avail
      (GzAvailPre prog gEnv m0 os0) (FrozenGzAvailPostE prog gEnv m0 os0))
    (Inf : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) Zlib.Inflate.inflateTU_fn_inflate
      (InflatePre prog gEnv m0 os0) (GzrInflatePostL prog gEnv m0 os0))
    (OS : GzdLoopObl h userExt A Inf false) (OT : GzdLoopObl h userExt A Inf true) :
    FrozenCallSafeSpec prog zlibPointerConfig (zlibExt userExt) gzreadTU_fn_gz_decomp
      (GzDecompPre prog gEnv m0 os0) (FrozenGzDecompPostCoh prog gEnv m0 os0) :=
  gzdDecompSpecCohI h userExt A Inf (gzd_iterObl_of h userExt A Inf false OS) (gzd_iterObl_of h userExt A Inf true OT)

end Zlib.Proof.GzreadDc

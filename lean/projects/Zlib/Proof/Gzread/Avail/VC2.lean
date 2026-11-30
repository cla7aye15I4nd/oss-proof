import Zlib.Proof.Gzread.Avail.VC1

/-! # `gz_avail` top-level VC assembly (`Zlib.Proof.GzreadAvailVC2`) -/

namespace Zlib.Proof
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof.GzlibCore
set_option maxRecDepth 200000

/-- The post-declaration VC of `gz_avail` in both modes, for every admissible entry state. -/
structure GzAvailBodyVC {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {userExt : ExtHandler}
    (L : FrozenCallSafeSpec prog zlibPointerConfig (zlibExt userExt) gzreadTU_fn_gz_load
      (GzLoadPre prog gEnv m0 os0) (FrozenGzLoadPostCoh prog gEnv m0 os0)) : Prop where
  safe : ∀ m os (gw : GzWitness), GzAvailPre prog gEnv m0 os0 m os [.ptr gw.gzBid 0] →
    GzAvailRestVC prog false (gzAvailSpecs L).toContracts gEnv
      (fnEntryPost gzreadTU_fn_gz_avail (FrozenGzAvailPostE prog gEnv m0 os0) m os [.ptr gw.gzBid 0]) m os gw.gzBid
  term : ∀ m os (gw : GzWitness), GzAvailPre prog gEnv m0 os0 m os [.ptr gw.gzBid 0] → os.readBudget.isSome = true →
    GzAvailRestVC prog true (gzAvailSpecs L).toTermSpecs.toContracts gEnv
      (fnEntryPost gzreadTU_fn_gz_avail (FrozenGzAvailPostE prog gEnv m0 os0) m os [.ptr gw.gzBid 0]) m os gw.gzBid

theorem gz_avail_vcFnSafeSplit {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) {userExt : ExtHandler}
    (L : FrozenCallSafeSpec prog zlibPointerConfig (zlibExt userExt) gzreadTU_fn_gz_load
      (GzLoadPre prog gEnv m0 os0) (FrozenGzLoadPostCoh prog gEnv m0 os0))
    (V : GzAvailBodyVC (prog := prog) (gEnv := gEnv) (m0 := m0) (os0 := os0) L) :
    vcFnSafeSplit prog zlibPointerConfig (gzAvailSpecs L) gzreadTU_fn_gz_avail
      (annotateCStmt (gzAvailCfg false) gzreadTU_fn_gz_avail.body) (annotateCStmt (gzAvailCfg true) gzreadTU_fn_gz_avail.body)
      (GzAvailPre prog gEnv m0 os0) (FrozenGzAvailPostE prog gEnv m0 os0) := by
  intro m os args _ _ hpre
  have hpre0 := hpre
  obtain ⟨gw, _, rfl, _⟩ := hpre
  refine ⟨fun _ => ?_, fun hbud => ?_⟩
  · show vcStmtGen false prog zlibPointerConfig (gzAvailSpecs L).toContracts
      (prog.fnStatics gzreadTU_fn_gz_avail.name ++ prog.globalEnv) gzreadTU_fn_gz_avail.retTy _
      (fnEntryState gzreadTU_fn_gz_avail m os [.ptr gw.gzBid 0]) _
    rw [show prog.fnStatics gzreadTU_fn_gz_avail.name = [] from h.prog_fnStatics_gz_avail, List.nil_append,
      h.base.globalEnv_eq]
    exact gzAvail_decls h (V.safe m os gw hpre0)
  · show vcStmtGen true prog zlibPointerConfig (gzAvailSpecs L).toTermSpecs.toContracts
      (prog.fnStatics gzreadTU_fn_gz_avail.name ++ prog.globalEnv) gzreadTU_fn_gz_avail.retTy _
      (fnEntryState gzreadTU_fn_gz_avail m os [.ptr gw.gzBid 0]) _
    rw [show prog.fnStatics gzreadTU_fn_gz_avail.name = [] from h.prog_fnStatics_gz_avail, List.nil_append,
      h.base.globalEnv_eq]
    exact gzAvail_decls h (V.term m os gw hpre0 hbud)

/-- `gz_avail` as the `gz_avail` field of `FrozenGzreadSpecs`, from the post-declaration VC. -/
noncomputable def gzAvailSpecOfBody {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (L : FrozenCallSafeSpec prog zlibPointerConfig (zlibExt userExt) gzreadTU_fn_gz_load
      (GzLoadPre prog gEnv m0 os0) (FrozenGzLoadPostCoh prog gEnv m0 os0))
    (V : GzAvailBodyVC (prog := prog) (gEnv := gEnv) (m0 := m0) (os0 := os0) L) :
    FrozenCallSafeSpec prog zlibPointerConfig (zlibExt userExt) gzreadTU_fn_gz_avail
      (GzAvailPre prog gEnv m0 os0) (FrozenGzAvailPostE prog gEnv m0 os0) :=
  gzAvailSpecOfVCE h userExt L _ _ (gz_avail_vcFnSafeSplit h L V)

end Zlib.Proof

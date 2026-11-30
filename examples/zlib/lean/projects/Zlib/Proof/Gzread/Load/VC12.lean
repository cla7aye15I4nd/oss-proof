import Zlib.Proof.Gzread.Load.VC11

/-! # `gz_load` assembly down to semantic exit obligations (`Zlib.Proof.GzreadLoadVC12`) -/

namespace Zlib.Proof
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof.GzlibCore
set_option maxRecDepth 200000

/-- Shared premises of the exit obligations: precondition, prologue stores, loop relation. -/
def GzLoadExitCtx {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (strict : Bool)
    (m : Mem) (os : OSState) (gw : GzWitness) (bb : BlockId) (bo : Nat) (len : BitVec 32) (hb : BlockId)
    (hoff : Int64) (m3 : Mem) (mc : Mem) (osc : OSState) (hv : BitVec 32) : Prop :=
  GzLoadPre prog gEnv m0 os0 m os [.ptr gw.gzBid 0, .ptr bb (Int64.ofNat bo), .int .u32 len, .ptr hb hoff] ∧
  bo + len.toNat < 2 ^ 63 ∧
  (strict = true → os.readBudget.isSome = true) ∧
  (∃ m1 m2, Sem.writeVal m gw.gzBid (Int64.ofInt (Int64.toInt 0 + 76)) (.int .i32) (.int .i32 0) = some m1 ∧
    Sem.writeVal m1 os0.errnoBlk 0 (.int .i32) (.int .i32 0) = some m2 ∧
    Sem.writeVal m2 hb hoff (.int .u32) (.int .u32 0) = some m3) ∧
  GzLoadLoopRel strict bb bo len hb hoff m3 os mc osc hv ∧
  Sem.readVal prog.tags mc hb hoff (.int .u32) = some (.int .u32 hv) ∧ hv.toNat ≤ len.toNat

/-- Remaining semantic / VC obligations of `gz_load` (one mode). -/
structure GzLoadExitObligations {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (strict : Bool) (contracts : ContractEnv) : Prop where
  done : ∀ m os gw bb bo len hb hoff m3 mc osc hv,
    GzLoadExitCtx (prog := prog) (gEnv := gEnv) (m0 := m0) (os0 := os0) strict m os gw bb bo len hb hoff m3 mc osc hv →
    hv = len → 0 < hv.toNat →
    FrozenGzLoadPostCoh prog gEnv m0 os0 m os [.ptr gw.gzBid 0, .ptr bb (Int64.ofNat bo), .int .u32 len, .ptr hb hoff]
      (.int .i32 0) mc osc
  eof : ∀ m os gw bb bo len hb hoff m3 mc osc hv (fdv gv : BitVec 32) (v : BitVec 64) m' os',
    GzLoadExitCtx (prog := prog) (gEnv := gEnv) (m0 := m0) (os0 := os0) strict m os gw bb bo len hb hoff m3 mc osc hv →
    gv.toNat = min (len - hv).toNat (2 ^ 30) →
    ReadPost mc osc [.int .i32 fdv, .ptr bb (Int64.ofNat (bo + hv.toNat)), .int .u64 (BitVec.ofInt 64 (gv.toNat : Int))]
      (.int .i64 v) m' os' →
    (BitVec.ofInt 32 v.toInt).toInt = 0 →
    StructAt prog.tags m' gw.gzBid 0 gzStateSchema true FieldVals.empty ∧
    ∀ mf, Sem.writeVal m' gw.gzBid (Int64.ofInt (Int64.toInt 0 + ((88 : Nat) : Int))) (.int .i32) (.int .i32 1) = some mf →
      FrozenGzLoadPostCoh prog gEnv m0 os0 m os [.ptr gw.gzBid 0, .ptr bb (Int64.ofNat bo), .int .u32 len, .ptr hb hoff]
        (.int .i32 0) mf os'
  err : ∀ m os gw bb bo len hb hoff m3 mc osc hv (fdv gv : BitVec 32) (v : BitVec 64) m' os' (K : ContPost),
    GzLoadExitCtx (prog := prog) (gEnv := gEnv) (m0 := m0) (os0 := os0) strict m os gw bb bo len hb hoff m3 mc osc hv →
    gv.toNat = min (len - hv).toNat (2 ^ 30) →
    ReadPost mc osc [.int .i32 fdv, .ptr bb (Int64.ofNat (bo + hv.toNat)), .int .u64 (BitVec.ofInt 64 (gv.toNat : Int))]
      (.int .i64 v) m' os' →
    (BitVec.ofInt 32 v.toInt).toInt < 0 →
    K.onReturn = (fnEntryPost gzreadTU_fn_gz_load (FrozenGzLoadPostCoh prog gEnv m0 os0) m os
      [.ptr gw.gzBid 0, .ptr bb (Int64.ofNat bo), .int .u32 len, .ptr hb hoff]).onReturn →
    vcStmtGen strict prog zlibPointerConfig contracts gEnv (.int .i32) K
      (SymState.mk (gzLoadRegsL gw.gzBid (.ptr bb (Int64.ofNat bo)) len hb hoff (.int .u32 gv)
        (.int .i32 (BitVec.ofInt 32 v.toInt))) [] m' os')
      (gzLoadErrBlock (gzLoadInv6 prog.tags strict) (gzLoadMeas prog.tags))

theorem gzLoadPostLoopVC_of {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) {strict : Bool} {contracts : ContractEnv}
    (O : GzLoadExitObligations (prog := prog) (gEnv := gEnv) (m0 := m0) (os0 := os0) strict contracts) :
    GzLoadPostLoopVC (prog := prog) (gEnv := gEnv) (m0 := m0) (os0 := os0) strict contracts := by
  intro m os gw bb bo len hb hoff m1 m2 m3 fdv hpre hbo hstr hw1 hw2 hw3 _
  refine ⟨fun mc osc hv gv v m' os' hrel hrd hle hgv hpo hrv => ?_, fun mc osc hv gv rv hrel hrd heq hpos hrv => ?_⟩
  · have hctx := (⟨hpre, hbo, hstr, ⟨m1, m2, hw1, hw2, hw3⟩, hrel, hrd, hle⟩ :
      GzLoadExitCtx (prog := prog) (gEnv := gEnv) (m0 := m0) (os0 := os0) strict m os gw bb bo len hb hoff m3 mc osc hv)
    refine gzLoad_postLoop h (fun hlt K hK => O.err m os gw bb bo len hb hoff m3 mc osc hv fdv gv v m' os' K hctx hgv hpo hlt hK)
      (fun hp => absurd hp (by omega)) (fun h0 => O.eof m os gw bb bo len hb hoff m3 mc osc hv fdv gv v m' os' hctx hgv hpo h0)
  · have hctx := (⟨hpre, hbo, hstr, ⟨m1, m2, hw1, hw2, hw3⟩, hrel, hrd, by rw [heq]; exact Nat.le_refl _⟩ :
      GzLoadExitCtx (prog := prog) (gEnv := gEnv) (m0 := m0) (os0 := os0) strict m os gw bb bo len hb hoff m3 mc osc hv)
    exact gzLoad_postLoop h (fun hlt => absurd hlt (by omega)) (fun _ => O.done m os gw bb bo len hb hoff m3 mc osc hv hctx heq hpos)
      (fun h0 => absurd h0 (by omega))

/-- `gz_load` as the `gz_load` field of `FrozenGzreadSpecs`, from the exit obligations of both modes. -/
noncomputable def gzLoadSpecOfExits {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (OS : GzLoadExitObligations (prog := prog) (gEnv := gEnv) (m0 := m0) (os0 := os0) false
      (gzLoadSpecs h userExt).toContracts)
    (OT : GzLoadExitObligations (prog := prog) (gEnv := gEnv) (m0 := m0) (os0 := os0) true
      (gzLoadSpecs h userExt).toTermSpecs.toContracts) :
    FrozenCallSafeSpec prog zlibPointerConfig (zlibExt userExt) gzreadTU_fn_gz_load
      (GzLoadPre prog gEnv m0 os0) (FrozenGzLoadPostCoh prog gEnv m0 os0) :=
  gzLoadSpecOfRest h userExt _ _ _ _
    (gzLoadRestVC_of_postLoop h (c := (readSafeSpec h.prog_fns_read
        fun _ _ _ _ => by simp [zlibExt, isStdLibcSym, stdLibcProtos]).toCallContract)
      rfl rfl rfl rfl rfl (fun _ _ _ hr _ => hr) rfl (gzLoadPostLoopVC_of h OS))
    (gzLoadRestVC_of_postLoop h (c := (readSafeSpec h.prog_fns_read
        fun _ _ _ _ => by simp [zlibExt, isStdLibcSym, stdLibcProtos]).toTermSpec.toCallContract)
      rfl rfl rfl rfl rfl (fun _ _ _ hr hs => ⟨hs rfl, hr⟩) rfl (gzLoadPostLoopVC_of h OT))

end Zlib.Proof

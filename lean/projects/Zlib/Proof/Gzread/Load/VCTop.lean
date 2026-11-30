import Zlib.Proof.Gzread.Load.VC1

/-! # `gz_load` top-level VC assembly (`Zlib.Proof.GzreadLoadVCTop`)

`gz_load_vcFnSafeSplit` reduces the `vcFnSafeSplit` obligation of `gz_load` (both modes) to the
VC of the statements after the prologue (`GzLoadRestVC`, the `do`-`while` loop and the exits),
and `gzLoadSpecOfRest` packages the result as the `gz_load` field of `FrozenGzreadSpecs`. -/

namespace Zlib.Proof
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof.GzlibCore
set_option maxRecDepth 200000

/-- Remaining VC of `gz_load` after the prologue, in one mode. -/
def GzLoadRestVC {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (strict : Bool) (contracts : ContractEnv)
    (inv : SymState → Nat → SymState → Prop) (meas : SymState → Nat) : Prop :=
  ∀ (m : Mem) (os : OSState) (gw : GzWitness) (bufPtr : Val) (len : BitVec 32) (hb : BlockId) (hoff : Int64)
    (m1 m2 m3 : Mem),
    GzLoadPre prog gEnv m0 os0 m os [.ptr gw.gzBid 0, bufPtr, .int .u32 len, .ptr hb hoff] →
    (strict = true → os.readBudget.isSome = true) →
    Sem.writeVal m gw.gzBid (Int64.ofInt (Int64.toInt 0 + 76)) (.int .i32) (.int .i32 0) = some m1 →
    Sem.writeVal m1 os0.errnoBlk 0 (.int .i32) (.int .i32 0) = some m2 →
    Sem.writeVal m2 hb hoff (.int .u32) (.int .u32 0) = some m3 →
    vcStmtListGen strict prog zlibPointerConfig contracts gEnv (.int .i32)
      (gzLoadKBlk (fnEntryPost gzreadTU_fn_gz_load (FrozenGzLoadPostCoh prog gEnv m0 os0) m os
        [.ptr gw.gzBid 0, bufPtr, .int .u32 len, .ptr hb hoff]) 4)
      { regs := gzLoadRegs1 gw.gzBid bufPtr len hb hoff, stack := [], mem := m3, os := os }
      ((gzLoadBodyList inv meas).drop 5)

theorem gz_load_vcFnSafeSplit {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (invS invT : SymState → Nat → SymState → Prop) (measS measT : SymState → Nat)
    (hS : GzLoadRestVC (prog := prog) (gEnv := gEnv) (m0 := m0) (os0 := os0) false
      (gzLoadSpecs h userExt).toContracts invS measS)
    (hT : GzLoadRestVC (prog := prog) (gEnv := gEnv) (m0 := m0) (os0 := os0) true
      (gzLoadSpecs h userExt).toTermSpecs.toContracts invT measT) :
    vcFnSafeSplit prog zlibPointerConfig (gzLoadSpecs h userExt) gzreadTU_fn_gz_load
      (annotateCStmt (gzLoadCfg invS measS) gzreadTU_fn_gz_load.body)
      (annotateCStmt (gzLoadCfg invT measT) gzreadTU_fn_gz_load.body)
      (GzLoadPre prog gEnv m0 os0) (FrozenGzLoadPostCoh prog gEnv m0 os0) := by
  intro m os args _ _ hpre
  have hpre0 := hpre
  obtain ⟨gw, bufPtr, len, havePtr, hb, hoff, rfl, hstep, rfl, hcell, _⟩ := hpre
  obtain ⟨hlib, hinv, _, hfresh, _⟩ := hstep
  obtain ⟨_, hgz_blk, ⟨_, _, _, hpath_f⟩, _⟩ := hinv
  have hsat := gzState_to_structAt_empty h hgz_blk hpath_f
  obtain ⟨eblk, heb, hes, hea, hep, _⟩ := hlib.2.2.errnoValid
  have herrEq := hlib.2.2.errnoBlkEq
  rw [herrEq] at heb
  have hge : gw.gzBid ≠ os0.errnoBlk := (hfresh gw.gzBid (by simp [GzWitness.ownedList])).2
  refine ⟨fun hbud => ?_, fun hbud => ?_⟩
  · show vcStmtGen false prog zlibPointerConfig (gzLoadSpecs h userExt).toContracts
      (prog.fnStatics gzreadTU_fn_gz_load.name ++ prog.globalEnv) gzreadTU_fn_gz_load.retTy _
      { regs := gzLoadRegs0 gw.gzBid bufPtr len hb hoff, stack := [], mem := m, os := os } _
    rw [show prog.fnStatics gzreadTU_fn_gz_load.name = [] from h.prog_fnStatics_gz_load, List.nil_append,
      h.base.globalEnv_eq]
    exact gzLoad_prologue h hsat heb hes hea hep hge hcell fun m1 m2 m3 hw1 hw2 hw3 =>
      hS m os gw bufPtr len hb hoff m1 m2 m3 hpre0 (fun hf => absurd hf (by decide)) hw1 hw2 hw3
  · show vcStmtGen true prog zlibPointerConfig (gzLoadSpecs h userExt).toTermSpecs.toContracts
      (prog.fnStatics gzreadTU_fn_gz_load.name ++ prog.globalEnv) gzreadTU_fn_gz_load.retTy _
      { regs := gzLoadRegs0 gw.gzBid bufPtr len hb hoff, stack := [], mem := m, os := os } _
    rw [show prog.fnStatics gzreadTU_fn_gz_load.name = [] from h.prog_fnStatics_gz_load, List.nil_append,
      h.base.globalEnv_eq]
    exact gzLoad_prologue h hsat heb hes hea hep hge hcell fun m1 m2 m3 hw1 hw2 hw3 =>
      hT m os gw bufPtr len hb hoff m1 m2 m3 hpre0 (fun _ => hbud) hw1 hw2 hw3

/-- `gz_load` as the `gz_load` field of `FrozenGzreadSpecs`, from the post-prologue VC in both
modes. -/
noncomputable def gzLoadSpecOfRest {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (invS invT : SymState → Nat → SymState → Prop) (measS measT : SymState → Nat)
    (hS : GzLoadRestVC (prog := prog) (gEnv := gEnv) (m0 := m0) (os0 := os0) false
      (gzLoadSpecs h userExt).toContracts invS measS)
    (hT : GzLoadRestVC (prog := prog) (gEnv := gEnv) (m0 := m0) (os0 := os0) true
      (gzLoadSpecs h userExt).toTermSpecs.toContracts invT measT) :
    FrozenCallSafeSpec prog zlibPointerConfig (zlibExt userExt) gzreadTU_fn_gz_load
      (GzLoadPre prog gEnv m0 os0) (FrozenGzLoadPostCoh prog gEnv m0 os0) :=
  gzLoadSpecOfVCCoh h userExt _ _ (gz_load_vcFnSafeSplit h userExt invS invT measS measT hS hT)

end Zlib.Proof

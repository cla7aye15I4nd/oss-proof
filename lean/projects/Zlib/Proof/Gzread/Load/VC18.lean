import Zlib.Proof.Gzread.Load.VC17

/-! # `gz_load` from semantic obligations (`Zlib.Proof.GzreadLoadVC18`)

`gzLoadSpecOfSem` builds the `gz_load` field of `FrozenGzreadSpecs` from purely semantic
obligations (no VC left): the normal exit (`done`), the EOF exit (`eof`), and the facts at the
error exit (`err`, `GzLoadErrSem`), for each of the two modes. -/

namespace Zlib.Proof
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof.GzlibCore
set_option maxRecDepth 200000

/-- Remaining semantic obligations of `gz_load` (one mode). -/
structure GzLoadSemObligations {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (strict : Bool) : Prop where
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
  err : GzLoadErrSem (prog := prog) (gEnv := gEnv) (m0 := m0) (os0 := os0) strict

noncomputable def gzLoadSpecOfSem {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (OS : GzLoadSemObligations (prog := prog) (gEnv := gEnv) (m0 := m0) (os0 := os0) false)
    (OT : GzLoadSemObligations (prog := prog) (gEnv := gEnv) (m0 := m0) (os0 := os0) true) :
    FrozenCallSafeSpec prog zlibPointerConfig (zlibExt userExt) gzreadTU_fn_gz_load
      (GzLoadPre prog gEnv m0 os0) (FrozenGzLoadPostCoh prog gEnv m0 os0) :=
  gzLoadSpecOfExits h userExt
    ⟨OS.done, OS.eof, gzLoad_err_of_sem h (hc2 := rfl) (gz_errorCoreSpec h userExt).sym_eq
      (gz_errorCoreSpec h userExt).retTy_eq (gz_errorCoreSpec h userExt).paramTys_eq
      (gz_errorCoreSpec h userExt).variadic_eq (fun _ _ _ hp _ => hp) rfl
      (hc3 := rfl) rfl rfl rfl rfl (fun _ _ _ hp _ => hp) rfl OS.err⟩
    ⟨OT.done, OT.eof, gzLoad_err_of_sem h (hc2 := rfl) (gz_errorCoreSpec h userExt).sym_eq
      (gz_errorCoreSpec h userExt).retTy_eq (gz_errorCoreSpec h userExt).paramTys_eq
      (gz_errorCoreSpec h userExt).variadic_eq (fun _ _ _ hp hs => ⟨hs rfl, hp⟩) rfl
      (hc3 := rfl) rfl rfl rfl rfl (fun _ _ _ hp hs => ⟨hs rfl, hp⟩) rfl OT.err⟩

end Zlib.Proof

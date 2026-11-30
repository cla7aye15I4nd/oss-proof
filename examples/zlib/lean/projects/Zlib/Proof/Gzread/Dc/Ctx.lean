import Zlib.Proof.Gzread.Dc.Reads
import Zlib.Proof.Gzread.Dc.Spec2

/-! # `gz_decomp`: callee pre/post of the iteration context (`Zlib.Proof.GzreadDcCtx`) -/

namespace Zlib.Proof.GzreadDc
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof Zlib.Proof.GzlibCore
  Zlib.Proof.Gzread
set_option maxRecDepth 200000

section
variable {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0)
  (userExt : ExtHandler)
  (A : FrozenCallSafeSpec prog zlibPointerConfig (zlibExt userExt) gzreadTU_fn_gz_avail
    (GzAvailPre prog gEnv m0 os0) (FrozenGzAvailPostE prog gEnv m0 os0))
  (Inf : FrozenCallSafeSpec prog zlibPointerConfig (zlibExt userExt) Zlib.Inflate.inflateTU_fn_inflate
    (InflatePre prog gEnv m0 os0) (GzrInflatePostL prog gEnv m0 os0))

theorem gzd_ctx_availPre {strict : Bool} {m : Mem} {os : OSState} {gz : BlockId} {had n : Nat}
    {m1 : Mem} {os1 : OSState} {args : List Val} (hb : strict = true → os1.readBudget.isSome = true)
    (hp : GzAvailPre prog gEnv m0 os0 m1 os1 args) :
    (gzdCtxOf h userExt A Inf strict m os gz had n).cA.pre m1 os1 args := by
  cases strict
  · show A.spec.pre m1 os1 args; rw [A.pre_eq]; exact hp
  · exact ⟨hb rfl, by show A.spec.pre m1 os1 args; rw [A.pre_eq]; exact hp⟩

theorem gzd_ctx_availPost {strict : Bool} {m : Mem} {os : OSState} {gz : BlockId} {had n : Nat}
    {m1 : Mem} {os1 : OSState} {args : List Val} {rv : Val} {m' : Mem} {os' : OSState}
    (hp : (gzdCtxOf h userExt A Inf strict m os gz had n).cA.post m1 os1 args rv m' os') :
    FrozenGzAvailPostE prog gEnv m0 os0 m1 os1 args rv m' os' := by
  cases strict
  · exact A.post_eq ▸ hp
  · exact A.post_eq ▸ hp

theorem gzd_ctx_inflatePre {strict : Bool} {m : Mem} {os : OSState} {gz : BlockId} {had n : Nat}
    {m1 : Mem} {os1 : OSState} (hb : strict = true → os1.readBudget.isSome = true)
    (hp : InflatePre prog gEnv m0 os0 m1 os1 [.ptr gz 136, .int .i32 (BitVec.ofInt 32 0)]) :
    (gzdCtxOf h userExt A Inf strict m os gz had n).cI.pre m1 os1 (gzdInfArgs gz) := by
  have e : gzdInfArgs gz = [.ptr gz 136, .int .i32 (BitVec.ofInt 32 0)] := by
    show [Val.ptr gz (Int64.ofInt ((0 : Int64).toInt + ((136 : Nat) : Int))), _] = _
    rw [gzd_h136]
  rw [e]
  cases strict
  · show Inf.spec.pre m1 os1 _; rw [Inf.pre_eq]; exact hp
  · exact ⟨hb rfl, by show Inf.spec.pre m1 os1 _; rw [Inf.pre_eq]; exact hp⟩

theorem gzd_ctx_inflatePost {strict : Bool} {m : Mem} {os : OSState} {gz : BlockId} {had n : Nat}
    {m1 : Mem} {os1 : OSState} {rv : Val} {m' : Mem} {os' : OSState}
    (hp : (gzdCtxOf h userExt A Inf strict m os gz had n).cI.post m1 os1 (gzdInfArgs gz) rv m' os') :
    GzrInflatePostL prog gEnv m0 os0 m1 os1 [.ptr gz 136, .int .i32 (BitVec.ofInt 32 0)] rv m' os' := by
  have e : gzdInfArgs gz = [.ptr gz 136, .int .i32 (BitVec.ofInt 32 0)] := by
    show [Val.ptr gz (Int64.ofInt ((0 : Int64).toInt + ((136 : Nat) : Int))), _] = _
    rw [gzd_h136]
  rw [e] at hp
  cases strict
  · exact Inf.post_eq ▸ hp
  · exact Inf.post_eq ▸ hp

theorem gzd_ctx_errPre {strict : Bool} {m : Mem} {os : OSState} {gz : BlockId} {had n : Nat}
    {m1 : Mem} {os1 : OSState} {args : List Val} (hb : strict = true → os1.readBudget.isSome = true)
    (hp : GzErrorCorePre prog gEnv m0 os0 m1 os1 args) :
    (gzdCtxOf h userExt A Inf strict m os gz had n).cE.pre m1 os1 args := by
  cases strict
  · show (gz_errorCoreSpec h userExt).spec.pre m1 os1 args; rw [(gz_errorCoreSpec h userExt).pre_eq]; exact hp
  · exact ⟨hb rfl, by
      show (gz_errorCoreSpec h userExt).spec.pre m1 os1 args; rw [(gz_errorCoreSpec h userExt).pre_eq]; exact hp⟩

theorem gzd_ctx_errPost {strict : Bool} {m : Mem} {os : OSState} {gz : BlockId} {had n : Nat}
    {m1 : Mem} {os1 : OSState} {args : List Val} {rv : Val} {m' : Mem} {os' : OSState}
    (hp : (gzdCtxOf h userExt A Inf strict m os gz had n).cE.post m1 os1 args rv m' os') :
    GzErrorCorePost prog gEnv m0 os0 m1 os1 args rv m' os' := by
  cases strict
  · exact (gz_errorCoreSpec h userExt).post_eq ▸ hp
  · exact (gz_errorCoreSpec h userExt).post_eq ▸ hp

/-- `GzAvailPre` at a loop-head-like state. -/
theorem gzd_availPre_of {m1 : Mem} {os1 : OSState} {gw : GzWitness} {sz : Nat}
    (hstep : GzReadStepPre prog gEnv m0 os0 m1 os1 gw)
    (hsz : readNatField? prog.tags m1 (.ptr gw.gzBid 0) "gz_state" "size" = some sz) (hpos : 0 < sz)
    (hhow : readIntField? prog.tags m1 (.ptr gw.gzBid 0) "gz_state" "how" = some 2) :
    GzAvailPre prog gEnv m0 os0 m1 os1 [.ptr gw.gzBid 0] :=
  ⟨gw, sz, rfl, hstep, hsz, hpos, fun how hh => by rw [hhow] at hh; cases hh; decide⟩

/-- Every `gz_avail` result is an `int`. -/
theorem gzd_availPost_rv {m1 : Mem} {os1 : OSState} {args : List Val} {rv : Val} {m' : Mem} {os' : OSState}
    (hp : FrozenGzAvailPostE prog gEnv m0 os0 m1 os1 args rv m' os') : ∃ r, rv = .int .i32 r := by
  obtain ⟨⟨⟨_, r, _, _, hrv, _⟩, _⟩, _⟩ := hp
  exact ⟨r, hrv⟩

end

end Zlib.Proof.GzreadDc

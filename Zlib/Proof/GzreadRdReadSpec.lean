import Zlib.Proof.GzreadRdReadVC4
import Zlib.Proof.GzreadRdRoom

/-! # `gz_read`: callee environment and the coherent spec from the loop obligation `GzrdReadLoopVC`
(`Zlib.Proof.GzreadRdReadSpec`)

`gzrdReadSpecL h userExt F L D invS invT measS measT LS LT` is `gz_read` against `FrozenGzReadPostCoh`;
its only remaining hypotheses `LS` / `LT` are the loop-and-tail VC `GzrdReadLoopVC` in both modes (with the loop
annotation `invS`/`measS`, `invT`/`measT` still to be chosen). -/

namespace Zlib.Proof.GzreadRd
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof Zlib.Proof.GzlibCore
set_option maxRecDepth 200000

/-- Callee environment of `gz_read`. -/
noncomputable def gzrdReadSpecs {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (F : FrozenCallSafeSpec prog zlibPointerConfig (zlibExt userExt) gzreadTU_fn_gz_fetch
      (GzFetchPre prog gEnv m0 os0) (Zlib.Proof.Gzread.FrozenGzFetchPostCoh prog gEnv m0 os0))
    (L : FrozenCallSafeSpec prog zlibPointerConfig (zlibExt userExt) gzreadTU_fn_gz_load
      (GzLoadPre prog gEnv m0 os0) (FrozenGzLoadPostCoh prog gEnv m0 os0))
    (D : FrozenCallSafeSpec prog zlibPointerConfig (zlibExt userExt) gzreadTU_fn_gz_decomp
      (GzDecompPre prog gEnv m0 os0) (Zlib.Proof.Gzread.FrozenGzDecompPostCoh prog gEnv m0 os0)) :
    SafeSpecEnv prog zlibPointerConfig (zlibExt userExt)
  | "gz_skip" => some (gzrdSkipSpecFull h userExt F).spec
  | "gz_fetch" => some F.spec
  | "gz_load" => some L.spec
  | "gz_decomp" => some D.spec
  | "gz_room" => some (gzrdRoomSpecS h userExt).spec.toSafeSpec
  | "gz_error" => some (gz_errorCoreSpec h userExt).spec.toSafeSpec
  | "memcpy" => some (memcpySpec h.prog_fns_memcpy fun _ _ _ _ => by simp [zlibExt, isStdLibcSym, stdLibcProtos]).toSafeSpec
  | _ => none

/-- The loop obligation of `gz_read` in mode `strict`. -/
def GzrdReadLoopObl (strict : Bool) (prog : Prog) (contracts : ContractEnv) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (inv : SymState → Nat → SymState → Prop) (meas : SymState → Nat) : Prop :=
  ∀ m os (gw : GzWitness) bufPtr len, GzReadPre prog gEnv m0 os0 m os [.ptr gw.gzBid 0, bufPtr, .int .u64 len] →
    GzReadStepPre prog gEnv m0 os0 m os gw → (strict = true → os.readBudget.isSome = true) →
    GzrdReadLoopVC prog strict contracts gEnv m0 os0 inv meas
      (fnEntryPost gzreadTU_fn_gz_read (FrozenGzReadPostCoh prog gEnv m0 os0) m os [.ptr gw.gzBid 0, bufPtr, .int .u64 len])
      m os gw bufPtr len

theorem gzrd_read_rest {strict : Bool} {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) {contracts : ContractEnv} {c : CallContract}
    {inv : SymState → Nat → SymState → Prop} {meas : SymState → Nat}
    (hc : contracts "gz_skip" = some c) (hsym : c.sym = "gz_skip") (hret : c.retTy = .int .i32)
    (hpt : c.paramTys = gzreadTU_fn_gz_skip.params.map (·.ty)) (hva : c.variadic = false)
    (HC : ∀ mA os args, (strict = true → os.readBudget.isSome = true) → GzSkipPre prog gEnv m0 os0 mA os args →
      c.pre mA os args ∧ ∀ rv m2 os2, c.post mA os args rv m2 os2 → FrozenGzSkipPostCoh prog gEnv m0 os0 mA os args rv m2 os2)
    (LO : GzrdReadLoopObl strict prog contracts gEnv m0 os0 inv meas)
    {m : Mem} {os : OSState} {gw : GzWitness} {bufPtr : Val} {len : BitVec 64}
    (hpre : GzReadPre prog gEnv m0 os0 m os [.ptr gw.gzBid 0, bufPtr, .int .u64 len])
    (hbud : strict = true → os.readBudget.isSome = true) :
    GzrdReadRestVC prog strict contracts gEnv inv meas
      (fnEntryPost gzreadTU_fn_gz_read (FrozenGzReadPostCoh prog gEnv m0 os0) m os [.ptr gw.gzBid 0, bufPtr, .int .u64 len])
      m os gw.gzBid bufPtr len := by
  have hpre0 := hpre
  obtain ⟨gwP, bufP, lenP, hargsP, hstP, _⟩ := hpre
  have he := hargsP
  simp only [List.cons.injEq, Val.ptr.injEq, and_true] at he
  obtain ⟨hg, -, -⟩ := he
  rw [hg] at hpre0 ⊢
  exact gzrd_read_lenCheck (gzrd_read_skipCheck h hc hsym hret hpt hva (fun mA args hp => HC mA os args hbud hp)
    hpre0 hstP (gzrd_read_inits (LO m os gwP bufPtr len hpre0 hstP hbud)))

/-- `gz_read` against `FrozenGzReadPostCoh`, from the loop obligations in both modes. -/
noncomputable def gzrdReadSpecL {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (F : FrozenCallSafeSpec prog zlibPointerConfig (zlibExt userExt) gzreadTU_fn_gz_fetch
      (GzFetchPre prog gEnv m0 os0) (Zlib.Proof.Gzread.FrozenGzFetchPostCoh prog gEnv m0 os0))
    (L : FrozenCallSafeSpec prog zlibPointerConfig (zlibExt userExt) gzreadTU_fn_gz_load
      (GzLoadPre prog gEnv m0 os0) (FrozenGzLoadPostCoh prog gEnv m0 os0))
    (D : FrozenCallSafeSpec prog zlibPointerConfig (zlibExt userExt) gzreadTU_fn_gz_decomp
      (GzDecompPre prog gEnv m0 os0) (Zlib.Proof.Gzread.FrozenGzDecompPostCoh prog gEnv m0 os0))
    (invS invT : SymState → Nat → SymState → Prop) (measS measT : SymState → Nat)
    (LS : GzrdReadLoopObl false prog (gzrdReadSpecs h userExt F L D).toContracts gEnv m0 os0 invS measS)
    (LT : GzrdReadLoopObl true prog (gzrdReadSpecs h userExt F L D).toTermSpecs.toContracts gEnv m0 os0 invT measT) :
    FrozenCallSafeSpec prog zlibPointerConfig (zlibExt userExt) gzreadTU_fn_gz_read
      (GzReadPre prog gEnv m0 os0) (FrozenGzReadPostCoh prog gEnv m0 os0) :=
  gzrdReadSpecCoh h userExt (gzrdReadSpecs h userExt F L D) invS invT measS measT
    ⟨fun m os gw bufPtr len hpre => gzrd_read_rest h rfl (gzrdSkipSpecFull h userExt F).sym_eq
        (gzrdSkipSpecFull h userExt F).retTy_eq (gzrdSkipSpecFull h userExt F).paramTys_eq
        (gzrdSkipSpecFull h userExt F).variadic_eq
        (fun mA os args _ hp => ⟨by
          show (gzrdSkipSpecFull h userExt F).spec.pre mA os args
          rw [(gzrdSkipSpecFull h userExt F).pre_eq]; exact hp, fun rv m2 os2 hpo => by
          have hpo' : (gzrdSkipSpecFull h userExt F).spec.post mA os args rv m2 os2 := hpo
          rw [(gzrdSkipSpecFull h userExt F).post_eq] at hpo'; exact hpo'⟩) LS hpre (fun h => absurd h (by decide)),
     fun m os gw bufPtr len hpre hbud => gzrd_read_rest h
        (c := (gzrdSkipSpecFull h userExt F).spec.toTermSpec.toCallContract) rfl (gzrdSkipSpecFull h userExt F).sym_eq
        (gzrdSkipSpecFull h userExt F).retTy_eq (gzrdSkipSpecFull h userExt F).paramTys_eq
        (gzrdSkipSpecFull h userExt F).variadic_eq
        (fun mA os args hb hp => ⟨⟨hb rfl, by
          show (gzrdSkipSpecFull h userExt F).spec.pre mA os args
          rw [(gzrdSkipSpecFull h userExt F).pre_eq]; exact hp⟩, fun rv m2 os2 hpo => by
          have hpo' : (gzrdSkipSpecFull h userExt F).spec.post mA os args rv m2 os2 := hpo
          rw [(gzrdSkipSpecFull h userExt F).post_eq] at hpo'; exact hpo'⟩) LT hpre (fun _ => hbud)⟩

end Zlib.Proof.GzreadRd

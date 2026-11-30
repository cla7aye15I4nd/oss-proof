import Zlib.Proof.Gzread.Dc.OblA
import Zlib.Proof.Gzread.Dc.Spec2

/-! # `gz_decomp`: the closed spec modulo the loop exits (`Zlib.Proof.GzreadDcSpec3`) -/

namespace Zlib.Proof.GzreadDc
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof Zlib.Proof.GzlibCore
  Zlib.Proof.Gzread
set_option maxRecDepth 200000

theorem gzd_bv32_inj {a b : Nat} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) (h : BitVec.ofNat 32 a = BitVec.ofNat 32 b) :
    a = b := by
  have := congrArg BitVec.toNat h
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this
  exact this

def gzdHadNat (l : RegEnv) : Nat :=
  match l with
  | [_, (_, .int _ bv, _), _, _] => bv.toNat
  | _ => 0

theorem gzd_loopObl_of {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (A : FrozenCallSafeSpec prog zlibPointerConfig (zlibExt userExt) gzreadTU_fn_gz_avail
      (GzAvailPre prog gEnv m0 os0) (FrozenGzAvailPostE prog gEnv m0 os0))
    (Inf : FrozenCallSafeSpec prog zlibPointerConfig (zlibExt userExt) Zlib.Inflate.inflateTU_fn_inflate
      (InflatePre prog gEnv m0 os0) (GzrInflatePostL prog gEnv m0 os0)) (strict : Bool)
    (EX : GzdExits h userExt A Inf strict) : GzdLoopObl h userExt A Inf strict := by
  intro m os gw gw' had ob ooff _ hb hg hE n m1 os1 hinv
  have hcore : GzdInvCore prog gEnv m0 os0 (gzdS0 gw.gzBid had m os) (gzdS0 gw.gzBid had m1 os1) := by
    cases strict
    · exact hinv.2
    · exact hinv.1
  obtain ⟨gwI, hadI, obI, ooffI, gw1, aout, hr0, _, hEI, _, _, hS⟩ := hcore
  have hgz : gw.gzBid = gwI.gzBid := congrArg (fun l => gzdGz { regs := l, stack := [], mem := m, os := os }) hr0
  have hhad0 := congrArg gzdHadNat hr0
  have hhad' : had = hadI := by
    have e1 : gzdHadNat (gzdS0 gw.gzBid had m os).regs = had := by
      show (BitVec.ofNat 32 had).toNat = had
      rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hE.2.2.2.2.2.2.1
    have e2 : gzdHadNat (gzrDecompRegs gwI.gzBid (.int .u32 (BitVec.ofNat 32 hadI)) (.int .i32 0)) = hadI := by
      show (BitVec.ofNat 32 hadI).toNat = hadI
      rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hEI.2.2.2.2.2.2.1
    rw [e1, e2] at hhad0; exact hhad0
  subst hhad'
  rw [hgz]
  refine gzd_oblA_main h userExt A Inf EX hEI hS (fun hs => hS.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by rw [hb]; exact hs))
    (fun hs rb a1 hrb ha1 => ?_)
  subst hs
  have e := gzd_meas_eq (tags := prog.tags) (had := .int .u32 (BitVec.ofNat 32 had)) (ret := .int .i32 0) hrb
    hS.2.2.1 ha1
  rw [← e, ← hgz]
  exact hinv.2

/-- `gz_decomp` against the coherent post, modulo the exit obligations of the loop in both modes. -/
noncomputable def gzdDecompSpecCohE {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (A : FrozenCallSafeSpec prog zlibPointerConfig (zlibExt userExt) gzreadTU_fn_gz_avail
      (GzAvailPre prog gEnv m0 os0) (FrozenGzAvailPostE prog gEnv m0 os0))
    (Inf : FrozenCallSafeSpec prog zlibPointerConfig (zlibExt userExt) Zlib.Inflate.inflateTU_fn_inflate
      (InflatePre prog gEnv m0 os0) (GzrInflatePostL prog gEnv m0 os0))
    (ES : GzdExits h userExt A Inf false) (ET : GzdExits h userExt A Inf true) :
    FrozenCallSafeSpec prog zlibPointerConfig (zlibExt userExt) gzreadTU_fn_gz_decomp
      (GzDecompPre prog gEnv m0 os0) (FrozenGzDecompPostCoh prog gEnv m0 os0) :=
  gzdDecompSpecCohL h userExt A Inf (gzd_loopObl_of h userExt A Inf false ES) (gzd_loopObl_of h userExt A Inf true ET)

end Zlib.Proof.GzreadDc

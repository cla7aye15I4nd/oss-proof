import Zlib.Proof.Gzread.Dc.ReadsE
import Zlib.Proof.Gzread.Dc.Ctx

/-! # `gz_decomp` (3): the back edge after `inflate` returned `Z_OK` (`Zlib.Proof.GzreadDcBackEdge`) -/

namespace Zlib.Proof.GzreadDc
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof Zlib.Proof.GzlibCore
  Zlib.Proof.Gzread
set_option maxRecDepth 200000

theorem gzd_inflate_aout {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m1 : Mem} {os1 : OSState} {gz : BlockId} {r : BitVec 32} {m' : Mem} {os' : OSState} {ao : Nat} {ai : Nat}
    (hao : readNatField? prog.tags m1 (.ptr gz 136) "z_stream_s" "avail_out" = some ao)
    (hai : readNatField? prog.tags m1 (.ptr gz 136) "z_stream_s" "avail_in" = some ai)
    (hL : GzrInflatePostL prog gEnv m0 os0 m1 os1 [.ptr gz 136, .int .i32 (BitVec.ofInt 32 0)] (.int .i32 r) m' os') :
    ∃ ao', readNatField? prog.tags m' (.ptr gz 136) "z_stream_s" "avail_out" = some ao' ∧ ao' ≤ ao ∧
      (0 < ai → 0 < ao → r.toInt = 0 ∨ r.toInt = 1 ∨ r.toInt = 2 ∨ r.toInt = -2 ∨ r.toInt = -3 ∨ r.toInt = -4) := by
  obtain ⟨⟨⟨hpost, _⟩, _⟩, _⟩ := hL
  obtain ⟨_, _, sP, fl, r', hargs, hret, hcase⟩ := hpost
  simp only [List.cons.injEq, and_true] at hargs
  obtain ⟨hsP, hfl⟩ := hargs
  subst hsP
  cases hret
  rcases hcase with ⟨hnull, _⟩ | ⟨sb, soff, _, _, _, _, _, _, aI, _, aO, aO', hsp, _, _, _, _,
    _, _, _, _, _, hai0, _, hao0, _, _, _, hao', _, hle_out, _, _, _, _, _, hcls, _⟩
  · cases hnull
  cases hsp
  rw [hao] at hao0; cases hao0
  rw [hai] at hai0; cases hai0
  refine ⟨aO', hao', hle_out, fun h1 h2 => hcls ?_ h1 h2⟩
  cases hfl; decide

/-- `GzdOblD` for `ret == Z_OK` from the `GzdOblE` reads and the loop-condition obligation. -/
theorem gzd_oblD_r0 (X : GzdCtx) {m : Mem} {os : OSState}
    (hE : ∃ vals zvals j msgv, StructAt X.prog.tags m X.gz 0 gzStateSchema true vals ∧
      vals "junk" = some (.int .i32 (BitVec.ofInt 32 j)) ∧ -2 ^ 31 ≤ j ∧ j < 2 ^ 31 ∧
      StructAt X.prog.tags m X.gz gzdZ zStreamSchema true zvals ∧
      readField? X.prog.tags m (.ptr X.gz gzdZ) "z_stream_s" "msg" = some msgv ∧
      (msgv = .null ∨ ∃ mb, msgv = .ptr mb 0))
    (HC : GzdOblCond X 0 m os) : GzdOblD X 0 m os := by
  obtain ⟨vals, zvals, j, msgv, h1, h2, h3, h4, h5, h6, h7⟩ := hE
  have z : (0 : BitVec 32).toInt = 0 := rfl
  refine ⟨fun hh => by rw [z] at hh; omega, fun hh => by rw [z] at hh; omega, fun _ _ _ =>
    ⟨vals, zvals, j, msgv, h1, h2, h3, h4, h5, h6, h7, fun _ => HC, fun hh => by rw [z] at hh; omega,
      fun hh => by rw [z] at hh; omega, fun hh => by rw [z] at hh; omega⟩⟩

/-- `GzdBack` from the loop-head state and the measure step. -/
theorem gzd_back_of {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0)
    (userExt : ExtHandler)
    (A : FrozenCallSafeSpec prog zlibPointerConfig (zlibExt userExt) gzreadTU_fn_gz_avail
      (GzAvailPre prog gEnv m0 os0) (FrozenGzAvailPostE prog gEnv m0 os0))
    (Inf : FrozenCallSafeSpec prog zlibPointerConfig (zlibExt userExt) Zlib.Inflate.inflateTU_fn_inflate
      (InflatePre prog gEnv m0 os0) (GzrInflatePostL prog gEnv m0 os0))
    {strict : Bool} {m : Mem} {os : OSState} {gw : GzWitness} {had : Nat} {ob : BlockId} {ooff : Int64} {n : Nat}
    (hE : GzdEntry prog gEnv m0 os0 m os gw had ob ooff)
    {m3 : Mem} {os3 : OSState} {gw3 : GzWitness} {aout3 a3 : Nat}
    (hS3 : GzdState prog gEnv m0 os0 m os gw had ob ooff m3 os3 gw3 aout3)
    (ha3 : readNatField? prog.tags m3 (.ptr gw.gzBid 136) "z_stream_s" "avail_in" = some a3)
    (hM : strict = true → ∃ rb, os3.readBudget = some rb ∧ gzrDecompMeas rb aout3 a3 < n) :
    GzdBack (gzdCtxOf h userExt A Inf strict m os gw.gzBid had n)
      ((gzdCtxOf h userExt A Inf strict m os gw.gzBid had n).st (.int .i32 0) m3 os3) := by
  have hcore : GzdInvCore prog gEnv m0 os0 (gzdS0 gw.gzBid had m os) (gzdS0 gw.gzBid had m3 os3) :=
    ⟨gw, had, ob, ooff, gw3, aout3, rfl, rfl, hE, rfl, rfl, hS3⟩
  cases strict
  · exact hcore
  · obtain ⟨rb, hrb, hlt⟩ := hM rfl
    have e := gzd_meas_eq (tags := prog.tags) (had := .int .u32 (BitVec.ofNat 32 had)) (ret := .int .i32 0) hrb
      hS3.2.2.1 ha3
    exact ⟨by show gzdMeas prog.tags (gzdS0 gw.gzBid had m3 os3) < n; rw [e]; exact hlt, hcore, rfl⟩

end Zlib.Proof.GzreadDc

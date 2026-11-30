import Zlib.Proof.Gzread.Dc.Tail1

/-! # `gz_decomp`: one loop iteration assembled from segments (a)–(e) (`Zlib.Proof.GzreadDcIter`)

The iteration VC is reduced to state-level obligations at the program points of the body:
`GzdOblA` (loop head) → `GzdOblB` (after the `gz_avail` test) → `GzdOblC` (`inflate` call) → `GzdOblJ`
(`junk` store) → `GzdOblD` (stream/mem error tests) → `GzdOblE` (data error test) → `GzdOblCond` (loop
condition: back edge `GzdBack` or exit `GzdTail`). Every `break` leads to `GzdTail` (the VC of the tail
statements after the loop). -/

namespace Zlib.Proof.GzreadDc
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof Zlib.Proof.GzlibCore
  Zlib.Proof.Gzread
set_option maxRecDepth 200000

/-- Context of one iteration. -/
structure GzdCtx where
  strict : Bool
  prog : Prog
  contracts : ContractEnv
  gEnv : Env
  inv : SymState → Nat → SymState → Prop
  meas : SymState → Nat
  K : ContPost
  s0 : SymState
  n : Nat
  gz : BlockId
  had : Nat
  cA : CallContract
  cI : CallContract
  cE : CallContract

abbrev GzdCtx.st (X : GzdCtx) (ret : Val) (m : Mem) (os : OSState) : SymState :=
  { regs := gzrDecompRegs X.gz (.int .u32 (BitVec.ofNat 32 X.had)) ret, stack := [], mem := m, os := os }

def GzdTail (X : GzdCtx) (s : SymState) : Prop :=
  vcStmtListGen X.strict X.prog zlibPointerConfig X.contracts X.gEnv (.int .i32) X.K s gzdTailList

def GzdBack (X : GzdCtx) (s : SymState) : Prop :=
  if X.strict then X.meas s < X.n ∧ X.inv X.s0 (X.meas s) s else X.inv X.s0 0 s

def GzdOblCond (X : GzdCtx) (r : BitVec 32) (m : Mem) (os : OSState) : Prop :=
  ∃ ao, readField? X.prog.tags m (.ptr X.gz gzdZ) "z_stream_s" "avail_out" = some (.int .u32 (BitVec.ofNat 32 ao)) ∧
    ao < 2 ^ 32 ∧ (ao ≠ 0 → r.toInt ≠ 1 → GzdBack X (X.st (.int .i32 r) m os)) ∧
    ((ao = 0 ∨ r.toInt = 1) → GzdTail X (X.st (.int .i32 r) m os))

def GzdOblE (X : GzdCtx) (r : BitVec 32) (m : Mem) (os : OSState) : Prop :=
  ∃ vals zvals j msgv, StructAt X.prog.tags m X.gz 0 gzStateSchema true vals ∧
    vals "junk" = some (.int .i32 (BitVec.ofInt 32 j)) ∧ -2 ^ 31 ≤ j ∧ j < 2 ^ 31 ∧
    StructAt X.prog.tags m X.gz gzdZ zStreamSchema true zvals ∧
    readField? X.prog.tags m (.ptr X.gz gzdZ) "z_stream_s" "msg" = some msgv ∧
    (msgv = .null ∨ ∃ mb, msgv = .ptr mb 0) ∧
    (r.toInt ≠ -3 → GzdOblCond X r m os) ∧
    (r.toInt = -3 → j = 1 → GzdJunkK X.prog m X.gz zvals fun m3 =>
      GzdTail X (X.st (.int .i32 (BitVec.ofInt 32 0)) m3 os)) ∧
    (r.toInt = -3 → j ≠ 1 → msgv = .null → GzdErrCall X.cE m os X.gz 3 gzdDataStr fun m'' os'' =>
      GzdTail X (X.st (.int .i32 r) m'' os'')) ∧
    (r.toInt = -3 → j ≠ 1 → ∀ mb, msgv = .ptr mb 0 →
      X.cE.pre m os [.ptr X.gz 0, .int .i32 (BitVec.ofInt 32 (-3)), .ptr mb 0] ∧
      ∀ rv m'' os'', X.cE.post m os [.ptr X.gz 0, .int .i32 (BitVec.ofInt 32 (-3)), .ptr mb 0] rv m'' os'' →
        GzdTail X (X.st (.int .i32 r) m'' os''))

def GzdOblD (X : GzdCtx) (r : BitVec 32) (m : Mem) (os : OSState) : Prop :=
  ((r.toInt = -2 ∨ r.toInt = 2) → GzdErrCall X.cE m os X.gz 2 gzdCorruptStr fun m'' os'' =>
      GzdTail X (X.st (.int .i32 r) m'' os'')) ∧
  (r.toInt = -4 → GzdErrCall X.cE m os X.gz 4 gzdOomStr fun m'' os'' =>
      GzdTail X (X.st (.int .i32 r) m'' os'')) ∧
  (r.toInt ≠ -2 → r.toInt ≠ 2 → r.toInt ≠ -4 → GzdOblE X r m os)

def GzdOblJ (X : GzdCtx) (r : BitVec 32) (m : Mem) (os : OSState) : Prop :=
  ∃ ao vals, readField? X.prog.tags m (.ptr X.gz gzdZ) "z_stream_s" "avail_out" =
      some (.int .u32 (BitVec.ofNat 32 ao)) ∧ ao < 2 ^ 32 ∧
    StructAt X.prog.tags m X.gz 0 gzStateSchema true vals ∧
    (ao < X.had → ∀ m', StructAt X.prog.tags m' X.gz 0 gzStateSchema true
        (vals.set "junk" (.int .i32 (BitVec.ofInt 32 0))) → MemMutRange m m' X.gz 68 72 → GzdOblD X r m' os) ∧
    (¬ ao < X.had → GzdOblD X r m os)

def GzdOblC (X : GzdCtx) (m : Mem) (os : OSState) : Prop :=
  X.cI.pre m os (gzdInfArgs X.gz) ∧
  ∀ rv m' os', X.cI.post m os (gzdInfArgs X.gz) rv m' os' → ∃ r : BitVec 32, rv = .int .i32 r ∧ GzdOblJ X r m' os'

def GzdOblB (X : GzdCtx) (m : Mem) (os : OSState) : Prop :=
  ∃ a vals ag, readField? X.prog.tags m (.ptr X.gz gzdZ) "z_stream_s" "avail_in" =
      some (.int .u32 (BitVec.ofNat 32 a)) ∧ a < 2 ^ 32 ∧
    StructAt X.prog.tags m X.gz 0 gzStateSchema true vals ∧
    vals "again" = some (.int .i32 (BitVec.ofInt 32 ag)) ∧ -2 ^ 31 ≤ ag ∧ ag < 2 ^ 31 ∧
    (a ≠ 0 → GzdOblC X m os) ∧
    (a = 0 → ag ≠ 0 → GzdTail X (X.st (.int .i32 0) m os)) ∧
    (a = 0 → ag = 0 → GzdErrCall X.cE m os X.gz 5 gzdEofStr fun m'' os'' =>
      GzdTail X (X.st (.int .i32 0) m'' os''))

def GzdOblA (X : GzdCtx) (m : Mem) (os : OSState) : Prop :=
  ∃ a, readField? X.prog.tags m (.ptr X.gz gzdZ) "z_stream_s" "avail_in" = some (.int .u32 (BitVec.ofNat 32 a)) ∧
    a < 2 ^ 32 ∧ (a ≠ 0 → GzdOblB X m os) ∧
    (∀ rv m' os', X.cA.post m os [.ptr X.gz 0] rv m' os' → ∃ r, rv = .int .i32 r) ∧
    (a = 0 → X.cA.pre m os [.ptr X.gz 0] ∧
      (∀ m' os', X.cA.post m os [.ptr X.gz 0] (.int .i32 (BitVec.ofInt 32 (-1))) m' os' →
        ∃ vals e, StructAt X.prog.tags m' X.gz 0 gzStateSchema true vals ∧
          vals "err" = some (.int .i32 (BitVec.ofInt 32 e)) ∧
          GzdTail X (X.st (.int .i32 (BitVec.ofInt 32 e)) m' os')) ∧
      (∀ r m' os', X.cA.post m os [.ptr X.gz 0] (.int .i32 r) m' os' → r.toInt ≠ -1 → GzdOblB X m' os'))

/-- Callee contract facts of the iteration. -/
structure GzdCallees (X : GzdCtx) : Prop where
  hcA : X.contracts "gz_avail" = some X.cA
  symA : X.cA.sym = "gz_avail"
  retA : X.cA.retTy = .int .i32
  ptA : X.cA.paramTys = gzreadTU_fn_gz_avail.params.map (·.ty)
  vaA : X.cA.variadic = false
  hcI : X.contracts "inflate" = some X.cI
  symI : X.cI.sym = "inflate"
  retI : X.cI.retTy = .int .i32
  ptI : X.cI.paramTys = Zlib.Inflate.inflateTU_fn_inflate.params.map (·.ty)
  vaI : X.cI.variadic = false
  hcE : X.contracts "gz_error" = some X.cE
  symE : X.cE.sym = "gz_error"
  retE : X.cE.retTy = .void
  ptE : X.cE.paramTys = Zlib.Gzlib.gzlibTU_fn_gz_error.params.map (·.ty)
  vaE : X.cE.variadic = false

abbrev GzdCtx.KI (X : GzdCtx) : ContPost :=
  gzdBlkK (gzrDecompLoopK X.strict X.prog X.contracts X.gEnv X.inv X.meas X.K X.s0 X.n)

theorem gzd_KI_break (X : GzdCtx) (ret : Val) (m : Mem) (os : OSState) (H : GzdTail X (X.st ret m os)) :
    X.KI.onBreak (X.st ret m os) := by
  show vcStmtListGen X.strict X.prog zlibPointerConfig X.contracts X.gEnv (.int .i32) X.K
    ((X.st ret m os).exitBlock 4 0) ((gzrDecompBodyList X.inv X.meas).drop 5)
  rw [gzd_exitBlock4, gzd_tail_eq]; exact H


theorem gzd_junkK_mono {prog : Prog} {m : Mem} {gz : BlockId} {zvals : FieldVals} {Q Q' : Mem → Prop}
    (hq : ∀ m3, Q m3 → Q' m3) (H : GzdJunkK prog m gz zvals Q) : GzdJunkK prog m gz zvals Q' := by
  intro m1 hz1 hmm1
  obtain ⟨vals1, hs1, Hk⟩ := H m1 hz1 hmm1
  exact ⟨vals1, hs1, fun m2 hs2 hmm2 m3 hs3 hmm3 => hq _ (Hk m2 hs2 hmm2 m3 hs3 hmm3)⟩

theorem gzd_iterCond {m0 : Mem} {os0 : OSState} (X : GzdCtx) (h : InitLibzAllProps X.prog X.gEnv m0 os0)
    {r : BitVec 32} {m : Mem} {os : OSState} (H : GzdOblCond X r m os) :
    X.KI.normal (X.st (.int .i32 r) m os) := by
  obtain ⟨ao, hao, ha32, HP, HQ⟩ := H
  show vcExprR X.prog zlibPointerConfig X.contracts X.gEnv ((X.st (.int .i32 r) m os).exitBlock 4 0) [] []
    (gzrDecompCond X.inv X.meas) fun vc _ s3 _ _ => vcBranch vc
      (if X.strict then X.meas s3 < X.n ∧ X.inv X.s0 (X.meas s3) s3 else X.inv X.s0 0 s3)
      (vcStmtListGen X.strict X.prog zlibPointerConfig X.contracts X.gEnv (.int .i32) X.K s3
        ((gzrDecompBodyList X.inv X.meas).drop 5))
  rw [gzd_exitBlock4]
  exact gzd_cond h hao ha32 (fun h1 h2 => HP h1 h2) (fun h1 => HQ h1)

theorem gzd_iterE {m0 : Mem} {os0 : OSState} (X : GzdCtx) (C : GzdCallees X)
    (h : InitLibzAllProps X.prog X.gEnv m0 os0) {r : BitVec 32} {m : Mem} {os : OSState} (H : GzdOblE X r m os) :
    vcStmtListGen X.strict X.prog zlibPointerConfig X.contracts X.gEnv (.int .i32) X.KI (X.st (.int .i32 r) m os)
      (gzdIterList.drop 6) := by
  obtain ⟨vals, zvals, j, msgv, hsat, hvj, hj1, hj2, hz, hmsg, hmv, HN, HJ, HE0, HE1⟩ := H
  exact gzd_segE h C.hcE C.symE C.retE C.ptE C.vaE hsat hvj hj1 hj2 hz hmsg hmv
    (fun h3 => gzd_iterCond X h (HN h3))
    (fun h3 hj => gzd_junkK_mono (fun m3 hq => gzd_KI_break X _ _ _ hq) (HJ h3 hj))
    (fun h3 hj h0 => gzd_errCall_mono (fun m'' os'' hq => gzd_KI_break X _ _ _ hq) (HE0 h3 hj h0))
    (fun h3 hj mb hmb => ⟨(HE1 h3 hj mb hmb).1, fun rv m'' os'' hpo =>
      gzd_KI_break X _ _ _ ((HE1 h3 hj mb hmb).2 rv m'' os'' hpo)⟩)

theorem gzd_iterD {m0 : Mem} {os0 : OSState} (X : GzdCtx) (C : GzdCallees X)
    (h : InitLibzAllProps X.prog X.gEnv m0 os0) {r : BitVec 32} {m : Mem} {os : OSState} (H : GzdOblD X r m os) :
    vcStmtListGen X.strict X.prog zlibPointerConfig X.contracts X.gEnv (.int .i32) X.KI (X.st (.int .i32 r) m os)
      (gzdIterList.drop 4) := by
  obtain ⟨H1, H2, HN⟩ := H
  exact gzd_segD h C.hcE C.symE C.retE C.ptE C.vaE
    (fun hr => gzd_errCall_mono (fun m'' os'' hq => gzd_KI_break X _ _ _ hq) (H1 hr))
    (fun hr => gzd_errCall_mono (fun m'' os'' hq => gzd_KI_break X _ _ _ hq) (H2 hr))
    (fun a b c => gzd_iterE X C h (HN a b c))

theorem gzd_iterJ {m0 : Mem} {os0 : OSState} (X : GzdCtx) (C : GzdCallees X)
    (h : InitLibzAllProps X.prog X.gEnv m0 os0) (hhad : X.had < 2 ^ 32) {r : BitVec 32} {m : Mem} {os : OSState}
    (H : GzdOblJ X r m os) :
    vcStmtListGen X.strict X.prog zlibPointerConfig X.contracts X.gEnv (.int .i32) X.KI (X.st (.int .i32 r) m os)
      (gzdIterList.drop 3) := by
  obtain ⟨ao, vals, hao, ha32, hsat, HL, HG⟩ := H
  exact gzd_segJ h hao ha32 hhad hsat (fun hl m' hs hmm => gzd_iterD X C h (HL hl m' hs hmm))
    (fun hl => gzd_iterD X C h (HG hl))

theorem gzd_iterC {m0 : Mem} {os0 : OSState} (X : GzdCtx) (C : GzdCallees X)
    (h : InitLibzAllProps X.prog X.gEnv m0 os0) (hhad : X.had < 2 ^ 32) {ret : Val} {m : Mem} {os : OSState}
    (H : GzdOblC X m os) :
    vcStmtListGen X.strict X.prog zlibPointerConfig X.contracts X.gEnv (.int .i32) X.KI (X.st ret m os)
      (gzdIterList.drop 2) :=
  gzd_segC h C.hcI C.symI C.retI C.ptI C.vaI H.1 (fun rv m' os' hpo =>
    let ⟨r, hr, HJ⟩ := H.2 rv m' os' hpo
    ⟨r, hr, gzd_iterJ X C h hhad HJ⟩)

theorem gzd_iterB {m0 : Mem} {os0 : OSState} (X : GzdCtx) (C : GzdCallees X)
    (h : InitLibzAllProps X.prog X.gEnv m0 os0) (hhad : X.had < 2 ^ 32) {m : Mem} {os : OSState}
    (H : GzdOblB X m os) :
    vcStmtListGen X.strict X.prog zlibPointerConfig X.contracts X.gEnv (.int .i32) X.KI (X.st (.int .i32 0) m os)
      (gzdIterList.drop 1) := by
  obtain ⟨a, vals, ag, hav, ha, hsat, hvag, h1, h2, HC, HAg, HE⟩ := H
  exact gzd_segB h C.hcE C.symE C.retE C.ptE C.vaE hav ha hsat hvag h1 h2 (fun h0 => gzd_iterC X C h hhad (HC h0))
    (fun h0 hg => gzd_KI_break X _ _ _ (HAg h0 hg))
    (fun h0 hg => gzd_errCall_mono (fun m'' os'' hq => gzd_KI_break X _ _ _ hq) (HE h0 hg))

/-- One iteration of the `gz_decomp` loop from the loop-head obligation `GzdOblA`. -/
theorem gzd_iter_of {m0 : Mem} {os0 : OSState} (X : GzdCtx) (C : GzdCallees X)
    (h : InitLibzAllProps X.prog X.gEnv m0 os0) (hhad : X.had < 2 ^ 32) {m : Mem} {os : OSState}
    (H : GzdOblA X m os) :
    vcStmtGen X.strict X.prog zlibPointerConfig X.contracts X.gEnv (.int .i32)
      (gzrDecompLoopK X.strict X.prog X.contracts X.gEnv X.inv X.meas X.K X.s0 X.n) (X.st (.int .i32 0) m os)
      (gzrDecompLoopBody X.inv X.meas) := by
  refine gzd_iter_block ?_
  obtain ⟨a, hav, ha, HN, Hrv, HZ⟩ := H
  exact gzd_segA h C.hcA C.symA C.retA C.ptA C.vaA hav ha (fun h0 => gzd_iterB X C h hhad (HN h0))
    (fun h0 => (HZ h0).1) Hrv
    (fun h0 m' os' hpo => let ⟨vals, e, hs, hve, HT⟩ := (HZ h0).2.1 m' os' hpo
      ⟨vals, e, hs, hve, gzd_KI_break X _ _ _ HT⟩)
    (fun h0 r m' os' hpo hr => gzd_iterB X C h hhad ((HZ h0).2.2 r m' os' hpo hr))

end Zlib.Proof.GzreadDc

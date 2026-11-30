import Zlib.Proof.Gzread.DecompMeas

/-! # `gz_decomp` body VC: interface, corrected structure, spec assembly (`Zlib.Proof.GzreadDcInv`)

## Target (lower agent, `GzreadDecompVC1`)
```
structure GzrDecompBodyVC (specs : SafeSpecEnv prog zlibPointerConfig (zlibExt userExt))
    (inv : SymState → Nat → SymState → Prop) (meas : SymState → Nat) : Prop where
  safe : ∀ m os (gw : GzWitness), GzDecompPre prog gEnv m0 os0 m os [.ptr gw.gzBid 0] →
    GzrDecompRestVC prog false specs.toContracts gEnv inv meas
      (fnEntryPost gzreadTU_fn_gz_decomp (FrozenGzDecompPostCoh prog gEnv m0 os0) m os [.ptr gw.gzBid 0]) m os gw.gzBid
  term : ∀ m os (gw : GzWitness), GzDecompPre … → os.readBudget.isSome = true →
    GzrDecompRestVC prog true specs.toTermSpecs.toContracts gEnv inv meas (fnEntryPost … ) m os gw.gzBid
gzrDecompSpecCoh h userExt specs inv meas V :
  FrozenCallSafeSpec prog zlibPointerConfig (zlibExt userExt) gzreadTU_fn_gz_decomp
    (GzDecompPre prog gEnv m0 os0) (FrozenGzDecompPostCoh prog gEnv m0 os0)
```
with `specs := gzrDecompSpecs h userExt A Inf` (`A` : `gz_avail` spec against `FrozenGzAvailPostE`,
`Inf` : `inflate` spec against `GzrInflatePostL`).

## Findings
* D1 (brief vs. DSL). The C text in the brief is not the patched source. `Zlib/Code/gzread.c.lean` `gz_decomp` is:
  `gz_avail` failure → `ret = state->err; break;`; empty input → `if (!state->again) gz_error(…); break;`;
  after `inflate`: `if (strm->avail_out < had) state->junk = 0;`; every error test ends in `break`
  (not `return -1`); `Z_DATA_ERROR` with `state->junk == 1` sets `avail_in = 0, eof = 1, how = LOOK,
  ret = Z_OK` and breaks; the tail is `x.have = had - avail_out; x.next = next_out - x.have;
  if (ret == Z_STREAM_END) { junk = 0; how = LOOK; return 0; } return ret != Z_OK ? -1 : 0;`.
  The plan below follows the DSL.
* D2 (`GzrDecompBodyVC` with one shared `inv`/`meas` is not inhabitable in general). `gzr_decomp_loop`
  requires, for the safe VC, `inv s0 0 s` on every reached state, and for the termination VC
  `∀ n s1, inv s0 n s1 → … meas s3 < n ∧ inv s0 (meas s3) s3`. With a single `inv` the term VC must
  then also be proved from `inv s0 0 s1` (which the safe VC needs to hold), i.e. show `meas s3 < 0`
  on a continuing iteration: impossible. `GzrDecompBodyVC.safe` drops the hypothesis
  `os.readBudget.isSome = false` that `vcFnSafeSplit` provides, so `inv` cannot tell the modes apart
  through the budget either. Local correction: `GzdDecompBodyVC` below takes one `(inv, meas)` pair per
  mode, and `gzdDecompSpecCohV` builds the same spec through the lower agent's `gzrDecompSpecCohOfVC`
  (which already accepts two annotation configs). `gzd_bodyVC_of_shared` relates the two structures.
* D3 (`FrozenGzDecompPostCoh` false for `state->err = Z_STREAM_END`). Neither `GzDecompPre` /
  `GzReadStepPre` nor `GzStateInvBase` bounds `gz_state.err`. With `err = 1`, `avail_in = 0`, `eof = 0`
  and the inflate state in `HEAD` (16180) with `bits = 0` at entry, `gz_avail` returns `-1` at once (its
  first test), `ret = state->err = 1 = Z_STREAM_END`, the loop breaks, `x.have = 0`, `how = LOOK`, and
  `gz_decomp` returns `0`. The post clause `r = 0 → xHave' = 0 → (eof' ≠ 0 ∧ …) ∨ (how' = 0 ∧ ∀ rb, … →
  rb' < rb ∨ (rb' = rb ∧ … (HEAD/bits 0 at entry → availIn' < availIn0)))` then needs `0 < 0` in the
  termination mode (budget `some`). zlib only ever stores error codes `≤ 0` in `state->err`; the gz
  invariant should say so (`err ≤ 0`, or at least `err ≠ 1`), or `GzDecompPre` should carry it.
  The proof below takes `err ≠ 1` as an explicit premise only where this path is reached (`GzdErrNe1`).
* D4 (`GzrDecompBodyVC` docs). The hand-off says "`inv s0 n s` … `n = meas s` (strict)": see D2, the
  non-strict instance must ignore `n`.

## Segment plan (files `GzreadDc*.lean`)
* `GzreadDcInv` (this file): corrected structure, spec assembly, measure.
* `GzreadDcLoop`: loop invariant `GzdLoopInv`, entry (`had` store, `HI`), reduction of
  `GzdDecompBodyVC` to one iteration `GzdIterVC` per mode.
* `GzreadDcIter*`: the iteration body split into statements (a) `gz_avail` test, (b) empty-input test,
  (c) `inflate` call, (c') `junk` store, (d) three error tests, (e) loop condition / back edge.
* `GzreadDcTail*`: the tail after the loop and the coherent post.
-/

namespace Zlib.Proof.GzreadDc
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof Zlib.Proof.GzlibCore
  Zlib.Proof.Gzread
set_option maxRecDepth 200000

/-- Locally corrected post-declaration VC of `gz_decomp` (D2): one annotation per mode. -/
structure GzdDecompBodyVC {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {userExt : ExtHandler}
    (specs : SafeSpecEnv prog zlibPointerConfig (zlibExt userExt))
    (invS : SymState → Nat → SymState → Prop) (measS : SymState → Nat)
    (invT : SymState → Nat → SymState → Prop) (measT : SymState → Nat) : Prop where
  safe : ∀ m os (gw : GzWitness), GzDecompPre prog gEnv m0 os0 m os [.ptr gw.gzBid 0] →
    os.readBudget.isSome = false →
    GzrDecompRestVC prog false specs.toContracts gEnv invS measS
      (fnEntryPost gzreadTU_fn_gz_decomp (FrozenGzDecompPostCoh prog gEnv m0 os0) m os [.ptr gw.gzBid 0]) m os gw.gzBid
  term : ∀ m os (gw : GzWitness), GzDecompPre prog gEnv m0 os0 m os [.ptr gw.gzBid 0] →
    os.readBudget.isSome = true →
    GzrDecompRestVC prog true specs.toTermSpecs.toContracts gEnv invT measT
      (fnEntryPost gzreadTU_fn_gz_decomp (FrozenGzDecompPostCoh prog gEnv m0 os0) m os [.ptr gw.gzBid 0]) m os gw.gzBid

/-- The lower agent's structure is the special case `invS = invT`, `measS = measT`. -/
theorem gzd_bodyVC_of_shared {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {userExt : ExtHandler}
    {specs : SafeSpecEnv prog zlibPointerConfig (zlibExt userExt)}
    {inv : SymState → Nat → SymState → Prop} {meas : SymState → Nat}
    (V : GzrDecompBodyVC (prog := prog) (gEnv := gEnv) (m0 := m0) (os0 := os0) specs inv meas) :
    GzdDecompBodyVC (prog := prog) (gEnv := gEnv) (m0 := m0) (os0 := os0) specs inv meas inv meas :=
  ⟨fun m os gw hp _ => V.safe m os gw hp, V.term⟩

theorem gzd_vcFnSafeSplit {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) {userExt : ExtHandler}
    (specs : SafeSpecEnv prog zlibPointerConfig (zlibExt userExt))
    {invS : SymState → Nat → SymState → Prop} {measS : SymState → Nat}
    {invT : SymState → Nat → SymState → Prop} {measT : SymState → Nat}
    (V : GzdDecompBodyVC (prog := prog) (gEnv := gEnv) (m0 := m0) (os0 := os0) specs invS measS invT measT) :
    vcFnSafeSplit prog zlibPointerConfig specs gzreadTU_fn_gz_decomp
      (annotateCStmt (gzrDecompCfg invS measS) gzreadTU_fn_gz_decomp.body)
      (annotateCStmt (gzrDecompCfg invT measT) gzreadTU_fn_gz_decomp.body)
      (GzDecompPre prog gEnv m0 os0) (FrozenGzDecompPostCoh prog gEnv m0 os0) := by
  intro m os args _ _ hpre
  have hpre0 := hpre
  obtain ⟨gw, _, _, _, rfl, _⟩ := hpre
  refine ⟨fun hb => ?_, fun hbud => ?_⟩
  · show vcStmtGen false prog zlibPointerConfig specs.toContracts
      (prog.fnStatics gzreadTU_fn_gz_decomp.name ++ prog.globalEnv) gzreadTU_fn_gz_decomp.retTy _
      (fnEntryState gzreadTU_fn_gz_decomp m os [.ptr gw.gzBid 0]) _
    rw [show prog.fnStatics gzreadTU_fn_gz_decomp.name = [] from h.prog_fnStatics_gz_decomp, List.nil_append,
      h.base.globalEnv_eq]
    exact gzr_decomp_decl h (V.safe m os gw hpre0 hb)
  · show vcStmtGen true prog zlibPointerConfig specs.toTermSpecs.toContracts
      (prog.fnStatics gzreadTU_fn_gz_decomp.name ++ prog.globalEnv) gzreadTU_fn_gz_decomp.retTy _
      (fnEntryState gzreadTU_fn_gz_decomp m os [.ptr gw.gzBid 0]) _
    rw [show prog.fnStatics gzreadTU_fn_gz_decomp.name = [] from h.prog_fnStatics_gz_decomp, List.nil_append,
      h.base.globalEnv_eq]
    exact gzr_decomp_decl h (V.term m os gw hpre0 hbud)

/-- `gz_decomp` against `FrozenGzDecompPostCoh` from the corrected body VC. -/
noncomputable def gzdDecompSpecCohV {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (specs : SafeSpecEnv prog zlibPointerConfig (zlibExt userExt))
    (invS : SymState → Nat → SymState → Prop) (measS : SymState → Nat)
    (invT : SymState → Nat → SymState → Prop) (measT : SymState → Nat)
    (V : GzdDecompBodyVC (prog := prog) (gEnv := gEnv) (m0 := m0) (os0 := os0) specs invS measS invT measT) :
    FrozenCallSafeSpec prog zlibPointerConfig (zlibExt userExt) gzreadTU_fn_gz_decomp
      (GzDecompPre prog gEnv m0 os0) (FrozenGzDecompPostCoh prog gEnv m0 os0) :=
  gzrDecompSpecCohOfVC h userExt specs _ _ (gzd_vcFnSafeSplit h specs V)

/-- The gz handle block of a `gz_decomp` frame (the `state` register, last in `gzrDecompRegs`). -/
def gzdGz (s : SymState) : BlockId :=
  match s.regs with
  | [_, _, _, (_, .ptr gz _, _)] => gz
  | _ => 0

/-- Loop measure (termination mode): `gzrDecompMeas budget avail_out avail_in`. -/
noncomputable def gzdMeas (tags : TypeEnv) (s : SymState) : Nat :=
  gzrDecompMeas (s.os.readBudget.getD 0)
    ((readNatField? tags s.mem (.ptr (gzdGz s) 136) "z_stream_s" "avail_out").getD 0)
    ((readNatField? tags s.mem (.ptr (gzdGz s) 136) "z_stream_s" "avail_in").getD 0)

theorem gzd_gz_regs (gz : BlockId) (had ret : Val) (m : Mem) (os : OSState) :
    gzdGz { regs := gzrDecompRegs gz had ret, stack := [], mem := m, os := os } = gz := rfl

theorem gzd_meas_eq {tags : TypeEnv} {gz : BlockId} {had ret : Val} {m : Mem} {os : OSState} {rb ao ai : Nat}
    (hb : os.readBudget = some rb)
    (hao : readNatField? tags m (.ptr gz 136) "z_stream_s" "avail_out" = some ao)
    (hai : readNatField? tags m (.ptr gz 136) "z_stream_s" "avail_in" = some ai) :
    gzdMeas tags { regs := gzrDecompRegs gz had ret, stack := [], mem := m, os := os } = gzrDecompMeas rb ao ai := by
  unfold gzdMeas; rw [gzd_gz_regs]; simp only [hb, hao, hai, Option.getD_some]

end Zlib.Proof.GzreadDc

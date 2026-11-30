import Zlib.Proof.Gzread.Fetch.Iter
import Zlib.Proof.Gzread.Fetch.Meas
import Zlib.Proof.Gzread.Fetch.Coh

/-! # `gz_fetch`: concrete loop invariant / measure and `GzrFetchBodyVC` from the per-arm obligation
(`Zlib.Proof.GzreadFetchBody`) -/

namespace Zlib.Proof.Gzread
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof Zlib.Proof.GzlibCore
set_option maxRecDepth 200000

/-- The `gz_state` block a register file points to. -/
def gzrFetchGz (s : SymState) : BlockId :=
  match s.regs.lookup "state" with
  | some (.ptr b _, _) => b
  | _ => 0

/-- Measure phase: `LOOK` 1; `GZIP` with the inflate state not header-ready 2; otherwise 0. -/
def gzrFetchPhase (tags : TypeEnv) (m : Mem) (gz : BlockId) : Nat :=
  match readIntField? tags m (.ptr gz 0) "gz_state" "how" with
  | some 0 => 1
  | some 2 =>
    match readField? tags m (.ptr gz 136) "z_stream_s" "state" with
    | some (.ptr st _) =>
      if readNatField? tags m (.ptr st 0) "inflate_state" "mode" = some 16180 ∧
          readNatField? tags m (.ptr st 0) "inflate_state" "bits" = some 0 then 0 else 2
    | _ => 2
  | _ => 0

/-- The `gz_fetch` loop measure (`gzFetchMeas` of read budget, `avail_in`, phase). -/
def gzrFetchMeasS (tags : TypeEnv) (s : SymState) : Nat :=
  gzFetchMeas (s.os.readBudget.getD 0)
    ((readNatField? tags s.mem (.ptr (gzrFetchGz s) 136) "z_stream_s" "avail_in").getD 0)
    (gzrFetchPhase tags s.mem (gzrFetchGz s))

/-- The `gz_fetch` loop invariant relative to the loop-entry state `s0`. -/
def gzrFetchInvS (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (s0 : SymState) (_n : Nat) (s : SymState) :
    Prop :=
  ∃ (gw gw1 : GzWitness) (room : Val), s0.regs = gzrFetchRegs gw.gzBid .undef ∧ s0.stack = [] ∧
    s.regs = gzrFetchRegs gw.gzBid room ∧ s.stack = [] ∧ gw1.gzBid = gw.gzBid ∧
    GzReadStepPre prog gEnv m0 os0 s0.mem s0.os gw ∧
    readNatField? prog.tags s0.mem (.ptr gw.gzBid 0) "gzFile_s" "have" = some 0 ∧
    GzrFetchInv prog gEnv m0 os0 s0.mem s0.os gw s.mem s.os gw1 ∧
    readNatField? prog.tags s.mem (.ptr gw.gzBid 0) "gzFile_s" "have" = some 0

/-- The terminating-mode invariant: additionally the measure is bounded by the loop counter. -/
def gzrFetchInvT (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (s0 : SymState) (n : Nat) (s : SymState) : Prop :=
  gzrFetchInvS prog gEnv m0 os0 s0 n s ∧ gzrFetchMeasS prog.tags s ≤ n

/-- Remaining obligation: one iteration of the loop body, from a state satisfying `inv`. -/
def GzrFetchIterObl (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (strict : Bool) (contracts : ContractEnv)
    (inv : SymState → Nat → SymState → Prop) (m : Mem) (os : OSState) (gw : GzWitness) : Prop :=
  ∀ n s1, (if strict then inv { regs := gzrFetchRegs gw.gzBid .undef, stack := [], mem := m, os := os } n s1 else
      n = 0 ∧ inv { regs := gzrFetchRegs gw.gzBid .undef, stack := [], mem := m, os := os } 0 s1) →
    vcStmtGen strict prog zlibPointerConfig contracts gEnv (.int .i32)
      (gzrFetchLoopK strict prog contracts gEnv inv (gzrFetchMeasS prog.tags)
        (gzLoadKBlk (fnEntryPost gzreadTU_fn_gz_fetch (FrozenGzFetchPostCoh prog gEnv m0 os0) m os [.ptr gw.gzBid 0]) 1)
        { regs := gzrFetchRegs gw.gzBid .undef, stack := [], mem := m, os := os } n)
      s1 (gzrFetchLoopBody inv (gzrFetchMeasS prog.tags))

theorem gzr_fetchRest_of_iter {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0)
    {strict : Bool} {contracts : ContractEnv} {inv : SymState → Nat → SymState → Prop} {m : Mem} {os : OSState}
    {gw : GzWitness}
    (hp : GzFetchPre prog gEnv m0 os0 m os [.ptr gw.gzBid 0])
    (HI : ∀ s0, gzrFetchInvS prog gEnv m0 os0 s0 0 s0 → if strict then inv s0 (gzrFetchMeasS prog.tags s0) s0 else inv s0 0 s0)
    (O : GzrFetchIterObl prog gEnv m0 os0 strict contracts inv m os gw) :
    GzrFetchRestVC prog strict contracts gEnv inv (gzrFetchMeasS prog.tags)
      (fnEntryPost gzreadTU_fn_gz_fetch (FrozenGzFetchPostCoh prog gEnv m0 os0) m os [.ptr gw.gzBid 0]) m os gw.gzBid := by
  refine gzr_fetch_errCheck h hp (gzr_fetch_loop (HI _ ?_) (fun n s1 hn => O n s1 hn))
  obtain ⟨gwP, hargs, hstep, hhave⟩ := hp
  simp only [List.cons.injEq, Val.ptr.injEq, and_true] at hargs
  rw [hargs]
  exact ⟨gwP, gwP, .undef, rfl, rfl, rfl, rfl, rfl, hstep, hhave, gzr_fetchInv_init hstep, hhave⟩

/-- `GzrFetchBodyVC` from the per-iteration obligations (safe: `gzrFetchInvS`; terminating: `gzrFetchInvT`). -/
theorem gzr_fetchBodyVC_of_iter {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) {userExt : ExtHandler}
    (specs : SafeSpecEnv prog zlibPointerConfig (zlibExt userExt))
    (OS : ∀ m os (gw : GzWitness), GzFetchPre prog gEnv m0 os0 m os [.ptr gw.gzBid 0] →
      GzrFetchIterObl prog gEnv m0 os0 false specs.toContracts (gzrFetchInvS prog gEnv m0 os0) m os gw)
    (OT : ∀ m os (gw : GzWitness), GzFetchPre prog gEnv m0 os0 m os [.ptr gw.gzBid 0] → os.readBudget.isSome = true →
      GzrFetchIterObl prog gEnv m0 os0 true specs.toTermSpecs.toContracts (gzrFetchInvT prog gEnv m0 os0) m os gw) :
    GzrFetchBodyVC (prog := prog) (gEnv := gEnv) (m0 := m0) (os0 := os0) specs (gzrFetchInvS prog gEnv m0 os0)
      (gzrFetchMeasS prog.tags) (gzrFetchInvT prog gEnv m0 os0) (gzrFetchMeasS prog.tags) :=
  ⟨fun m os gw hp => gzr_fetchRest_of_iter h hp (fun _ h0 => h0) (OS m os gw hp),
   fun m os gw hp hb => gzr_fetchRest_of_iter h hp (fun _ h0 => ⟨h0, Nat.le_refl _⟩) (OT m os gw hp hb)⟩

/-- Remaining obligation per `switch` arm: from a state satisfying `inv` (which implies `gzrFetchInvS`),
with `state->how = hw`, the VC of the arm selected by `hw` (`LOOK` = 0, `COPY` = 1, `GZIP` = 2, `default`). -/
def GzrFetchArmObl (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (strict : Bool) (contracts : ContractEnv)
    (inv : SymState → Nat → SymState → Prop) (m : Mem) (os : OSState) (gw : GzWitness) : Prop :=
  ∀ n room m1 os1 (gwE gw1 : GzWitness) hw,
    (if strict then inv { regs := gzrFetchRegs gw.gzBid .undef, stack := [], mem := m, os := os } n
        { regs := gzrFetchRegs gw.gzBid room, stack := [], mem := m1, os := os1 } else
      n = 0 ∧ inv { regs := gzrFetchRegs gw.gzBid .undef, stack := [], mem := m, os := os } 0
        { regs := gzrFetchRegs gw.gzBid room, stack := [], mem := m1, os := os1 }) →
    gwE.gzBid = gw.gzBid → GzReadStepPre prog gEnv m0 os0 m os gwE →
    GzrFetchInv prog gEnv m0 os0 m os gwE m1 os1 gw1 → gw1.gzBid = gw.gzBid →
    readIntField? prog.tags m1 (.ptr gw.gzBid 0) "gz_state" "how" = some hw →
    match AnnStmt.findSwitchAnnTarget hw (gzrFetchSwitchBody inv (gzrFetchMeasS prog.tags)) with
    | none => (gzLoadKBlk (gzrFetchLoopK strict prog contracts gEnv inv (gzrFetchMeasS prog.tags)
        (gzLoadKBlk (fnEntryPost gzreadTU_fn_gz_fetch (FrozenGzFetchPostCoh prog gEnv m0 os0) m os [.ptr gw.gzBid 0]) 1)
        { regs := gzrFetchRegs gw.gzBid .undef, stack := [], mem := m, os := os } n) 3).normal
          { regs := gzrFetchRegs gw.gzBid room, stack := [], mem := m1, os := os1 }
    | some tgt => vcStmtGen strict prog zlibPointerConfig contracts gEnv (.int .i32)
        { gzLoadKBlk (gzrFetchLoopK strict prog contracts gEnv inv (gzrFetchMeasS prog.tags)
            (gzLoadKBlk (fnEntryPost gzreadTU_fn_gz_fetch (FrozenGzFetchPostCoh prog gEnv m0 os0) m os [.ptr gw.gzBid 0]) 1)
            { regs := gzrFetchRegs gw.gzBid .undef, stack := [], mem := m, os := os } n) 3 with
          onBreak := (gzLoadKBlk (gzrFetchLoopK strict prog contracts gEnv inv (gzrFetchMeasS prog.tags)
            (gzLoadKBlk (fnEntryPost gzreadTU_fn_gz_fetch (FrozenGzFetchPostCoh prog gEnv m0 os0) m os [.ptr gw.gzBid 0]) 1)
            { regs := gzrFetchRegs gw.gzBid .undef, stack := [], mem := m, os := os } n) 3).normal }
        { regs := gzrFetchRegs gw.gzBid room, stack := [], mem := m1, os := os1 } tgt

theorem gzr_how_of_inv {tP cX cI : Bool} {tags : TypeEnv} {gEnv : Env} {m : Mem} {gw : GzWitness}
    (h : GzStateInvBase tP cX cI tags gEnv m gw)
    (hmd : readIntField? tags m (.ptr gw.gzBid 0) "gz_state" "mode" = some 7247) :
    ∃ hw, readIntField? tags m (.ptr gw.gzBid 0) "gz_state" "how" = some hw := by
  rcases h with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, r1, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, _, _, H, _⟩
  rw [hmd] at r1; cases r1
  obtain ⟨_, hw, _, _, _, hh, _⟩ := H rfl
  exact ⟨hw, hh⟩

theorem gzr_fetchIter_of_arms {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0)
    {strict : Bool} {contracts : ContractEnv} {inv : SymState → Nat → SymState → Prop} {m : Mem} {os : OSState}
    {gw : GzWitness} (hproj : ∀ s0 n s, inv s0 n s → gzrFetchInvS prog gEnv m0 os0 s0 n s)
    (A : GzrFetchArmObl prog gEnv m0 os0 strict contracts inv m os gw) :
    GzrFetchIterObl prog gEnv m0 os0 strict contracts inv m os gw := by
  intro n s1 hn
  have hinv : inv { regs := gzrFetchRegs gw.gzBid .undef, stack := [], mem := m, os := os } n s1 := by
    cases strict <;> simp only [Bool.false_eq_true, ↓reduceIte] at hn ⊢ <;> first | exact hn | (rw [hn.1]; exact hn.2)
  obtain ⟨gwE, gw1, room, hr0, _, hr1, hs1, hg1, hstE, _, I, _⟩ := hproj _ _ _ hinv
  rcases s1 with ⟨r1, stk1, m1, os1⟩
  dsimp only at hr1 hs1 I
  subst hr1; subst hs1
  have hgE : gwE.gzBid = gw.gzBid := by
    have := congrArg (fun r : RegEnv => r.lookup "state") hr0
    simp [RegEnv.lookup] at this
    exact this.symm
  rw [hgE] at hg1
  have I0 := I
  obtain ⟨S1, _⟩ := I
  obtain ⟨hw, hhw⟩ := gzr_how_of_inv S1.2.1 S1.2.2.1
  obtain ⟨gzb, hgzb, hgzk, hgzp, hgzs, hgza⟩ := S1.2.1.2.1
  obtain ⟨plen, _, _, hpath⟩ := S1.2.1.2.2.1
  have hI := S1.1.1
  obtain ⟨hw1, hw2, hrd⟩ := readVal_i32_of_readIntField?_schema (gzStateLayoutOK_of_init hI) rfl
    (by gz_schema_field_tac : gzStateSchema.field? "how" = some _) rfl hhw
  have hsat := (gzState_to_structAt_empty hI ⟨gzb, hgzb, hgzk, hgzp, hgzs, hgza⟩ hpath).withField
    (by gz_schema_field_tac : gzStateSchema.field? "how" = some _) hrd
  rw [hg1] at hhw hsat
  rw [hgE] at hn ⊢
  refine gzr_fetch_iterBody (hw := hw) h hsat (by simp [FieldVals.set]) (fun iv hiv => ?_)
  have e : iv = hw := by
    rw [← hiv]; show (BitVec.ofInt 32 hw).toInt = hw
    rw [BitVec.toInt_ofInt]; exact Int.bmod_eq_of_le (by omega) (by omega)
  subst e
  exact A n room m1 os1 gwE gw1 _ hn hgE hstE I0 hg1 hhw

/-- `gz_fetch` against the coherent post, from the per-arm obligations. -/
noncomputable def gzrFetchSpecCohArms {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (specs : SafeSpecEnv prog zlibPointerConfig (zlibExt userExt))
    (AS : ∀ m os (gw : GzWitness), GzFetchPre prog gEnv m0 os0 m os [.ptr gw.gzBid 0] →
      GzrFetchArmObl prog gEnv m0 os0 false specs.toContracts (gzrFetchInvS prog gEnv m0 os0) m os gw)
    (AT : ∀ m os (gw : GzWitness), GzFetchPre prog gEnv m0 os0 m os [.ptr gw.gzBid 0] → os.readBudget.isSome = true →
      GzrFetchArmObl prog gEnv m0 os0 true specs.toTermSpecs.toContracts (gzrFetchInvT prog gEnv m0 os0) m os gw) :
    FrozenCallSafeSpec prog zlibPointerConfig (zlibExt userExt) gzreadTU_fn_gz_fetch
      (GzFetchPre prog gEnv m0 os0) (FrozenGzFetchPostCoh prog gEnv m0 os0) :=
  gzrFetchSpecCoh h userExt specs _ _ _ _ (gzr_fetchBodyVC_of_iter h specs
    (fun m os gw hp => gzr_fetchIter_of_arms h (fun _ _ _ x => x) (AS m os gw hp))
    (fun m os gw hp hb => gzr_fetchIter_of_arms h (fun _ _ _ x => x.1) (AT m os gw hp hb)))

end Zlib.Proof.Gzread

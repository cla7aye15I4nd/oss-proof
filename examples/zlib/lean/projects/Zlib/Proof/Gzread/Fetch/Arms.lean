import Zlib.Proof.Gzread.Fetch.Look2

/-! # `gz_fetch`: the `switch` dispatch (`LOOK` proved, `default` unreachable; `COPY` / `GZIP` arm
obligations) (`Zlib.Proof.GzreadFetchArms`) -/

namespace Zlib.Proof.Gzread
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof Zlib.Proof.GzlibCore
set_option maxRecDepth 200000

/-- The continuation of a `switch` arm. -/
abbrev gzrFetchArmK (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (strict : Bool) (contracts : ContractEnv)
    (inv : SymState → Nat → SymState → Prop) (m : Mem) (os : OSState) (gw : GzWitness) (n : Nat) : ContPost :=
  { gzLoadKBlk (gzrFetchLoopK strict prog contracts gEnv inv (gzrFetchMeasS prog.tags)
      (gzLoadKBlk (fnEntryPost gzreadTU_fn_gz_fetch (FrozenGzFetchPostCoh prog gEnv m0 os0) m os [.ptr gw.gzBid 0]) 1)
      { regs := gzrFetchRegs gw.gzBid .undef, stack := [], mem := m, os := os } n) 3 with
    onBreak := (gzLoadKBlk (gzrFetchLoopK strict prog contracts gEnv inv (gzrFetchMeasS prog.tags)
      (gzLoadKBlk (fnEntryPost gzreadTU_fn_gz_fetch (FrozenGzFetchPostCoh prog gEnv m0 os0) m os [.ptr gw.gzBid 0]) 1)
      { regs := gzrFetchRegs gw.gzBid .undef, stack := [], mem := m, os := os } n) 3).normal }

/-- Remaining obligation for the `COPY` (`d = 5`, `how = 1`) or `GZIP` (`d = 10`, `how = 2`) arm. -/
def GzrFetchArmVC (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (strict : Bool) (contracts : ContractEnv)
    (inv : SymState → Nat → SymState → Prop) (hwv : Int) (d : Nat) (m : Mem) (os : OSState) (gw : GzWitness) : Prop :=
  ∀ n room m1 os1 (gwE gw1 : GzWitness),
    (if strict then inv { regs := gzrFetchRegs gw.gzBid .undef, stack := [], mem := m, os := os } n
        { regs := gzrFetchRegs gw.gzBid room, stack := [], mem := m1, os := os1 } else
      n = 0 ∧ inv { regs := gzrFetchRegs gw.gzBid .undef, stack := [], mem := m, os := os } 0
        { regs := gzrFetchRegs gw.gzBid room, stack := [], mem := m1, os := os1 }) →
    gwE.gzBid = gw.gzBid → GzReadStepPre prog gEnv m0 os0 m os gwE →
    GzrFetchInv prog gEnv m0 os0 m os gwE m1 os1 gw1 → gw1.gzBid = gw.gzBid →
    readIntField? prog.tags m1 (.ptr gw.gzBid 0) "gz_state" "how" = some hwv →
    vcStmtGen strict prog zlibPointerConfig contracts gEnv (.int .i32)
      (gzrFetchArmK prog gEnv m0 os0 strict contracts inv m os gw n)
      { regs := gzrFetchRegs gw.gzBid room, stack := [], mem := m1, os := os1 }
      (.block (.nop :: (gzrFetchCaseList inv (gzrFetchMeasS prog.tags)).drop d))

theorem gzr_fetchArmObl_of {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0)
    {strict : Bool} {contracts : ContractEnv} {inv : SymState → Nat → SymState → Prop}
    {m : Mem} {os : OSState} {gw : GzWitness}
    (hproj : ∀ s0 n s, inv s0 n s → gzrFetchInvS prog gEnv m0 os0 s0 n s)
    (hXg : ∀ n (S : SymState),
      gzrFetchInvS prog gEnv m0 os0 { regs := gzrFetchRegs gw.gzBid .undef, stack := [], mem := m, os := os } 0 S →
      (strict = true → gzrFetchMeasS prog.tags S < n) →
      if strict then gzrFetchMeasS prog.tags S < n ∧
          inv { regs := gzrFetchRegs gw.gzBid .undef, stack := [], mem := m, os := os } (gzrFetchMeasS prog.tags S) S
        else inv { regs := gzrFetchRegs gw.gzBid .undef, stack := [], mem := m, os := os } 0 S)
    (hng : ∀ n s1, inv { regs := gzrFetchRegs gw.gzBid .undef, stack := [], mem := m, os := os } n s1 →
      strict = true → gzrFetchMeasS prog.tags s1 ≤ n)
    (hbud : strict = true → os.readBudget.isSome = true)
    (hsL : ∃ c, contracts "gz_look" = some c)
    (hcL : ∀ c, contracts "gz_look" = some c → c.sym = "gz_look" ∧ c.retTy = .int .i32 ∧
      c.paramTys = gzreadTU_fn_gz_look.params.map (·.ty) ∧ c.variadic = false ∧
      (∀ mm oo args, (strict = true → oo.readBudget.isSome = true) → GzLookPre prog gEnv m0 os0 mm oo args →
        c.pre mm oo args) ∧
      (∀ mm oo args rv m' os', c.post mm oo args rv m' os' → GzrLookAt prog gEnv m0 os0 mm oo args rv m' os'))
    (HC : GzrFetchArmVC prog gEnv m0 os0 strict contracts inv 1 5 m os gw)
    (HG : GzrFetchArmVC prog gEnv m0 os0 strict contracts inv 2 10 m os gw) :
    GzrFetchArmObl prog gEnv m0 os0 strict contracts inv m os gw := by
  intro n room m1 os1 gwE gw1 hw hn hgE hstE I hg1 hhow
  have hinv : inv { regs := gzrFetchRegs gw.gzBid .undef, stack := [], mem := m, os := os } n
      { regs := gzrFetchRegs gw.gzBid room, stack := [], mem := m1, os := os1 } := by
    cases strict <;> simp only [Bool.false_eq_true, ↓reduceIte] at hn ⊢ <;> first | exact hn | (rw [hn.1]; exact hn.2)
  obtain ⟨gwA, _, _, hrA, _, _, _, _, _, hhaveA, _, hhave1A⟩ := hproj _ _ _ hinv
  have hgA : gwA.gzBid = gw.gzBid := by
    have := congrArg (fun r : RegEnv => r.lookup "state") hrA
    simp [RegEnv.lookup] at this
    exact this.symm
  dsimp only at hhaveA hhave1A
  rw [hgA] at hhaveA hhave1A
  have hhow1 := hhow
  rw [← hg1] at hhow1
  rcases gzr_how_range_of_inv I.1.2.1 I.1.2.2.1 hhow1 with rfl | rfl | rfl
  · rw [gzr_fetchTgt0]
    dsimp only
    obtain ⟨c, hc⟩ := hsL
    exact gzr_fetchArm_look h ⟨c, hc⟩
      (fun c hc => let ⟨a1, a2, a3, a4, a5, a6⟩ := hcL c hc
        ⟨a1, a2, a3, a4, fun mm args hp => a5 mm os1 args (fun hs => I.2.2.2.2.2.1 (hbud hs)) hp, a6⟩)
      (fun S hS hlt => hXg n S hS hlt) (fun hs => ⟨hng n _ hinv hs, I.2.2.2.2.2.1 (hbud hs)⟩) hgE hstE hhaveA I hg1
      hhave1A hhow
  · rw [gzr_fetchTgt1]
    exact HC n room m1 os1 gwE gw1 hn hgE hstE I hg1 hhow
  · rw [gzr_fetchTgt2]
    exact HG n room m1 os1 gwE gw1 hn hgE hstE I hg1 hhow

end Zlib.Proof.Gzread

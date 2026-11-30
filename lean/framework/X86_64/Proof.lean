import X86_64.Semantics
import X86_64.ABI

/-!
# Generic x86-64 Safety Proof Infrastructure (`X86_64.Proof`)

Deterministic step-to-star lifting, `runN` characterization, safety/termination
guarantees from finite execution, and System V ABI external-call lifting (`asmExt`).
-/

namespace X86_64.Proof

open X86_64 X86_64.Sem X86_64.ABI

theorem asmStar_head {s s' s'' : AsmState}
    (h1 : AsmStep s s') (h2 : AsmStar s' s'') : AsmStar s s'' := by
  induction h2 with
  | refl => exact .tail (.refl s) h1
  | tail _ hstep ih => exact .tail ih hstep

theorem asmStar_trans {s1 s2 s3 : AsmState}
    (h1 : AsmStar s1 s2) (h2 : AsmStar s2 s3) : AsmStar s1 s3 := by
  induction h2 with
  | refl => exact h1
  | tail _ hstep ih => exact .tail ih hstep

theorem stepDet_returned (rv : AsmVal) (m : C99.Mem) :
    stepDet (.returned rv m) = .returned rv m := rfl

theorem stepDet_ub : stepDet .ub = .ub := rfl

theorem runN_returned (n : Nat) (rv : AsmVal) (m : C99.Mem) :
    runN n (.returned rv m) = .returned rv m := by
  induction n with
  | zero => rfl
  | succ k ih => simp [runN, stepDet_returned, ih]

theorem runN_ub (n : Nat) : runN n .ub = .ub := by
  induction n with
  | zero => rfl
  | succ k ih => simp [runN, stepDet_ub, ih]

theorem runN_add (m n : Nat) (s : AsmState) :
    runN (m + n) s = runN n (runN m s) := by
  induction m generalizing s with
  | zero => simp [runN]
  | succ k ih =>
    rw [Nat.succ_add, runN, runN]
    exact ih (stepDet s)

theorem exists_runN_of_asmStar {s s' : AsmState} (h : AsmStar s s') :
    ∃ n, runN n s = s' := by
  induction h with
  | refl => exact ⟨0, rfl⟩
  | tail _ hstep ih =>
    obtain ⟨n, hn⟩ := ih
    refine ⟨n + 1, ?_⟩
    rw [runN_add, hn, runN, runN, hstep.2]

theorem asmStar_of_running_det {fn : AsmFn} {pc : Nat} {regs : RegFile} {fl : Flags}
    {mem : C99.Mem} {ir : RegFile} {s' : AsmState}
    (h : stepDet (.running fn pc regs fl mem ir) = s') :
    AsmStar (.running fn pc regs fl mem ir) s' :=
  .tail (.refl _) ⟨⟨fn, pc, regs, fl, mem, ir, rfl⟩, h⟩

/-- Helper to advance one deterministic step in a safety+postcondition proof. -/
theorem asm_step_reach {fn : AsmFn} {pc : Nat} {regs : RegFile} {fl : Flags}
    {mem : C99.Mem} {ir : RegFile} {s1 sf : AsmState}
    (hstep : stepDet (.running fn pc regs fl mem ir) = s1)
    (hrest : AsmStar s1 sf) :
    AsmStar (.running fn pc regs fl mem ir) sf :=
  asmStar_head ⟨⟨fn, pc, regs, fl, mem, ir, rfl⟩, hstep⟩ hrest

theorem asmSafe_of_star_returned {s : AsmState} {rv : AsmVal} {m : C99.Mem}
    (hstar : AsmStar s (.returned rv m)) : AsmSafe s := by
  obtain ⟨n, hn⟩ := exists_runN_of_asmStar hstar
  intro sf hsf
  obtain ⟨k, hk⟩ := exists_runN_of_asmStar hsf
  cases sf with
  | running _ _ _ _ _ _ => trivial
  | returned _ _ => trivial
  | ub =>
    exfalso
    by_cases hkn : k ≤ n
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkn
      rw [runN_add, hk, runN_ub] at hn
      cases hn
    · have hnk : n ≤ k := Nat.le_of_not_ge hkn
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hnk
      rw [runN_add, hn, runN_returned] at hk
      cases hk

/-- Because `stepDet` is deterministic, reaching `.returned` implies BOTH `AsmSafe`
and `AsmTerminatesSafely`! -/
theorem asmTerm_of_star_returned {s : AsmState} {rv : AsmVal} {m : C99.Mem}
    (hstar : AsmStar s (.returned rv m)) : AsmTerminatesSafely s :=
  ⟨asmSafe_of_star_returned hstar, rv, m, hstar⟩

/-- Uniqueness of returned state under deterministic x86-64 semantics. -/
theorem asmStar_returned_unique {s : AsmState} {rv1 rv2 : AsmVal} {m1 m2 : C99.Mem}
    (h1 : AsmStar s (.returned rv1 m1)) (h2 : AsmStar s (.returned rv2 m2)) :
    rv1 = rv2 ∧ m1 = m2 := by
  obtain ⟨n1, hn1⟩ := exists_runN_of_asmStar h1
  obtain ⟨n2, hn2⟩ := exists_runN_of_asmStar h2
  have h1' : runN (n1 + n2) s = .returned rv1 m1 := by
    rw [runN_add, hn1, runN_returned]
  have h2' : runN (n1 + n2) s = .returned rv2 m2 := by
    rw [Nat.add_comm, runN_add, hn2, runN_returned]
  rw [h1'] at h2'
  cases h2'
  exact ⟨rfl, rfl⟩

/-- Soundness bridge: if an assembly function satisfies `AsmContractSafe` and `c.pre`,
then `asmExt` has a valid `.ok` transition satisfying `c.post` and NEVER steps to `.ub`. -/
theorem asmExt_safe_of_contract {prog : AsmProg} {sigs : String → Option C99.FnSig}
    {fallback : C99.ExtHandler} {c : AsmContract}
    (hsafe : AsmContractSafe prog sigs c)
    {m : C99.Mem} {os : C99.OSState} {args : List C99.Val} {asmArgsVal : List AsmVal}
    (hlen : args.length = c.paramTys.length)
    (hpre : c.pre m args)
    (hasm : args.mapM cValToAsmVal = some asmArgsVal) :
    (∃ ret m', asmExt prog sigs fallback c.fnName args m os (.ok ret m' os) ∧
      c.post m args ret m') ∧
    ¬ asmExt prog sigs fallback c.fnName args m os .ub := by
  rcases hsafe with ⟨fn, hfn, hsig, hbody⟩
  obtain ⟨rv, m', ret, hret, hpost, hall⟩ := hbody m args asmArgsVal hlen hpre hasm
  have hExtOk : AsmExtOk prog sigs c.fnName args m os ret m' os := by
    refine ⟨fn, c.retTy, c.paramTys, asmArgsVal, hfn, hsig, hlen, hasm, rfl, ?_⟩
    intro ir hir
    obtain ⟨s0, hinit, _, hstar⟩ := hall ir hir
    exact ⟨s0, rv, hinit, hstar, hret⟩
  have his : (prog.fns c.fnName).isSome = true := by simp [hfn]
  constructor
  · refine ⟨ret, m', ?_, hpost⟩
    simp only [asmExt, his, ↓reduceIte]
    exact hExtOk
  · simp only [asmExt, his, ↓reduceIte]
    exact fun hnot => hnot ⟨ret, m', os, hExtOk⟩

end X86_64.Proof

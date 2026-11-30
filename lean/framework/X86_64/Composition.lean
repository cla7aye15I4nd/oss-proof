import X86_64.Proof

namespace Spec.Compose

open C99 X86_64 X86_64.ABI X86_64.Proof

/-- Composition of C99 `ExtHandler` with verified `X86_64.AsmProg`:
1. Every verified `AsmContract` executes safely without UB under `asmExt`.
2. Any non-assembly symbol delegates identically to `fallback`. -/
theorem compose_c_and_asm {prog : AsmProg} {sigs : String → Option FnSig}
    {fallback : C99.ExtHandler} {contracts : List AsmContract}
    (hverified : ∀ c ∈ contracts, AsmContractSafe prog sigs c) :
    (∀ c ∈ contracts, ∀ m os args asmArgs,
      args.length = c.paramTys.length →
      c.pre m args →
      args.mapM cValToAsmVal = some asmArgs →
      (∃ ret m', asmExt prog sigs fallback c.fnName args m os (.ok ret m' os) ∧
        c.post m args ret m') ∧
      ¬ asmExt prog sigs fallback c.fnName args m os .ub) ∧
    (∀ sym args m os out, prog.fns sym = none →
      (asmExt prog sigs fallback sym args m os out ↔ fallback sym args m os out)) := by
  constructor
  · intro c hc m os args asmArgs hlen hpre hasm
    exact asmExt_safe_of_contract (hverified c hc) hlen hpre hasm
  · intro sym args m os out hnone
    simp [asmExt, hnone]

end Spec.Compose

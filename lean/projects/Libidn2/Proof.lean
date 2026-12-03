import Libidn2
import Libidn2.Safety
import Libidn2.Proof.Common
import Libidn2.Proof.Switch
import Libidn2.Proof.StatFseterr
import Libidn2.Proof.LibcWrappers
import Libidn2.Proof.Unistr
import Libidn2.Proof.AsciiP
import Libidn2.Proof.U32Strlen
import Libidn2.Proof.Inferred
import Libidn2.Proof.Inferred2

set_option maxRecDepth 2000000

namespace Libidn2.Proof

open C99 Machine C99.Sem C99.Spec Libidn2.Spec

private theorem liftFrame {prog : Prog} {env : Env} {m : Mem} {os : OSState}
    {c : FnContract Unit} {args : List Val}
    (h : ∃ s, callState prog env m os c.fnName args = some s ∧
      Safe prog strict Libc.ExtStep s ∧
      TerminatesSafely prog strict Libc.ExtStep s ∧
      ∀ rv m' os', Star (Step prog strict Libc.ExtStep) s (.returned rv m' os') →
        ValHasCTy c.retTy rv ∧
        c.post prog.tags (fun _ => False) () m args rv m' () ∧
        FramePreserved m m' (fun b => c.modSet prog.tags (fun _ => False) () m args b)) :
    ∃ s, callState prog env m os c.fnName args = some s ∧
      Safe prog strict Libc.ExtStep s ∧
      TerminatesSafely prog strict Libc.ExtStep s ∧
      ∀ rv m' os', Star (Step prog strict Libc.ExtStep) s (.returned rv m' os') →
        ValHasCTy c.retTy rv ∧
        c.post prog.tags (fun _ => False) () m args rv m' () ∧
        FramePreserved m m' (fun b => c.modSet prog.tags (fun _ => False) () m args b ∨
          (false = true ∧ m.blocks b = none ∧ rv = .ptr b 0)) := by
  obtain ⟨s, hs, hsafe, hterm, hpost⟩ := h
  refine ⟨s, hs, hsafe, hterm, fun rv m' os' hstar => ?_⟩
  obtain ⟨ht, hp, hfr⟩ := hpost rv m' os' hstar
  exact ⟨ht, hp, hfr.mono fun _ h => Or.inl h⟩

theorem safety : Goal.safety := by
  refine ⟨?_, ?_⟩
  · obtain ⟨gb, sb, str, eb, prog, env, m0, os0, hinit⟩ := Common.initProg_exists
    exact ⟨gb, sb, str, eb, by rw [hinit]; rfl⟩
  · intro gb sb str eb prog env m0 os0 init c hc m os args _ len typed pre
    have typed' : ∀ p ∈ c.paramTys.zip args, ValHasCTy p.1 p.2 :=
      fun p hp => typed p.1 p.2 hp
    unfold Libidn2.allContracts at hc
    simp only [List.mem_append] at hc
    rcases hc with (((((((((hc | hc) | hc) | hc) | hc) | hc) | hc) | hc) | hc) | hc)
    · exact liftFrame (LibcWrappers.free_contracts init hc m os args len typed' pre)
    · exact liftFrame (Switch.cctype_contracts init hc m os args len typed')
    · exact liftFrame (Switch.error_contracts init hc m os args len typed')
    · exact liftFrame (Switch.context_contracts init hc m os args len typed')
    · exact liftFrame (LibcWrappers.memeq_contracts init hc m os args len typed' pre)
    · exact liftFrame (StatFseterr.stat_time_contracts init hc m os args len typed' pre)
    · exact liftFrame (StatFseterr.fseterr_contracts init hc m os args len pre)
    · exact liftFrame (LibcWrappers.u8_strlen_contracts init hc m os args len pre)
    · exact liftFrame (LibcWrappers.u32_cpy_contracts init hc m os args len typed' pre)
    · exact liftFrame (Unistr.u8_mblen_contracts init hc m os args len typed' pre)

end Libidn2.Proof

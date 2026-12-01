import Libpsl.Proof.Lookup
import Libpsl.Proof.GetUtfMode

/-! Public calls of the lookup translation unit, including preservation of its initial data. -/

namespace Libpsl.Proof

open C99 Machine C99.Sem C99.Spec C99.Proof Libpsl.Spec Libpsl.Lookup

private theorem lookup_contracts :
    Libpsl.lookupContracts = [LookupStringInFixedSet_contract, GetUtfMode_contract] := rfl

theorem lookup_contract_safe {globBase staticBase strBase : Nat → UInt64} {errnoBase : UInt64}
    {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (hi : initProg Libpsl.lookupFiles globBase staticBase strBase errnoBase = some (prog, gEnv, m0, os0))
    (c : FnContract Unit) (hc : c ∈ Libpsl.lookupContracts) : ContractSafe prog gEnv m0 c := by
  rw [lookup_contracts] at hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact lookup_safe hi
  · exact getUtfMode_safe hi

/-- Initialization establishes the input invariant without any caller obligation. -/
theorem lookup_globals_init (m0 : Mem) : RoGlobalsKept m0 m0 :=
  fun _ _ hb _ _ => hb

/-- Each completed public call preserves the input invariant for the next public call. -/
theorem lookup_globals_after_call {globBase staticBase strBase : Nat → UInt64} {errnoBase : UInt64}
    {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (hi : initProg Libpsl.lookupFiles globBase staticBase strBase errnoBase = some (prog, gEnv, m0, os0))
    {c : FnContract Unit} (hc : c ∈ Libpsl.lookupContracts) {m m' : Mem} {os os' : OSState} {args : List Val}
    {s0 : RunState} {rv : Val} (hkeep : RoGlobalsKept m0 m)
    (hp : c.pre prog.tags (fun _ => False) () m args) (ht : ArgsWellTyped c.paramTys args)
    (hcall : callState prog gEnv m os c.fnName args = some s0)
    (hr : Star (Step prog strictPointerConfig libcExt) s0 (.returned rv m' os')) : RoGlobalsKept m0 m' := by
  have hs := lookup_contract_safe hi c hc m hkeep os args s0 hp ht hcall
  have hf := (hs.2.2 rv m' os' hr).2
  intro b blk hb hk hro
  have hbm := hkeep b blk hb hk hro
  refine (hf.1 b (by simp [hbm]) ?_).trans hbm
  rw [lookup_contracts] at hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl <;> intro hmod
  · simp only [LookupStringInFixedSet_contract] at hmod
    repeat' split at hmod
    all_goals exact hmod
  · simp only [GetUtfMode_contract] at hmod
    repeat' split at hmod
    all_goals exact hmod

/-- A sequence from library initialization can allocate, fill and release caller buffers between
calls. The global table is available for each invocation. -/
theorem lookup_globals_after_actions {globBase staticBase strBase : Nat → UInt64} {errnoBase : UInt64}
    {prog : Prog} {gEnv : Env} {m0 m : Mem} {os0 : OSState}
    (hi : initProg Libpsl.lookupFiles globBase staticBase strBase errnoBase = some (prog, gEnv, m0, os0))
    (actions : Star (LookupAction prog gEnv) m0 m) : RoGlobalsKept m0 m := by
  induction actions with
  | refl => exact lookup_globals_init m0
  | tail _ action ih =>
    cases action with
    | call h =>
      obtain ⟨c, hc, _, _, _, _, _, hp, ht, hcall, hr⟩ := h
      exact lookup_globals_after_call hi hc ih hp ht hcall hr
    | alloc sz al perm kind base init hs ha hb =>
      intro b blk hblk hk hro
      have h := ih b blk hblk hk hro
      exact (alloc_blocks_ne _ _ _ _ _ _ _ _ _ _ (Nat.ne_of_lt (lt_nextBlock_of_some h))).trans h
    | @write m' target off bs hw =>
      intro b blk hblk hk hro
      have h := ih b blk hblk hk hro
      by_cases he : b = target
      · subst target
        unfold Mem.writeBytes at hw
        split at hw
        · contradiction
        · next blk' hb' =>
          have : blk' = blk := Option.some.inj (hb'.symm.trans h)
          subst blk'
          simp [hro, reduceCtorEq] at hw
      · exact (writeBytes_blocks_ne hw he).trans h
    | @free m' target hf =>
      intro b blk hblk hk hro
      have h := ih b blk hblk hk hro
      by_cases he : b = target
      · subst target
        simp [Mem.free, h, hk, reduceCtorEq] at hf
      · unfold Mem.free at hf
        split at hf
        · split at hf
          · cases hf
            simpa [he] using h
          · cases hf
        · cases hf
    | leave stack =>
      intro b blk hblk hk hro
      have h := ih b blk hblk hk hro
      exact freeStack_blocks_mem_nonstack _ stack h (by simp [hk])

/-- A lookup call in a history starting at initialization needs only its public contract. -/
theorem lookup_safe_after_actions {globBase staticBase strBase : Nat → UInt64} {errnoBase : UInt64}
    {prog : Prog} {gEnv : Env} {m0 m : Mem} {os0 : OSState}
    (hi : initProg Libpsl.lookupFiles globBase staticBase strBase errnoBase = some (prog, gEnv, m0, os0))
    (actions : Star (LookupAction prog gEnv) m0 m) {c : FnContract Unit} (hc : c ∈ Libpsl.lookupContracts) :
    CallSafeAt prog gEnv m c :=
  lookup_contract_safe hi c hc m (lookup_globals_after_actions hi actions)

theorem lookup_safety : Goal.lookup_safety := by
  intro globBase staticBase strBase errnoBase prog gEnv m0 os0 hi
  obtain ⟨b, blk, facts, hb, hk, hp, _⟩ := libpsl_init hi
  obtain ⟨eb, he⟩ := facts.env
  refine ⟨lookup_contract_safe hi, b, blk, ?_, hb, hk, hp, ?_⟩
  · rw [he]
    rfl
  · intro m actions
    have kept := lookup_globals_after_actions hi actions
    exact ⟨kept b blk hb hk hp, fun _ hc => lookup_safe_after_actions hi actions hc⟩

end Libpsl.Proof

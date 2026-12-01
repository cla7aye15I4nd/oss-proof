import C99.LP64
import C99.Proof.WP

/-! The extension preserves strict-safe executions and returns only addresses in their original block. -/

namespace C99.LP64

open C99.Sem C99.Proof Machine

theorem inBlock_sound {m : Mem} {b : BlockId} {addr : UInt64} {align : Nat} {v : Val}
    (h : inBlock m b addr align = some v) :
    ∃ blk off, m.blocks b = some blk ∧ v = .ptr b off ∧ Mem.inBounds blk off 0 ∧
      Mem.isAligned blk off align ∧ m.addrOf b off = some addr := by
  cases live : m.blocks b with
  | none => simp [inBlock, live] at h
  | some blk =>
    let delta := addr.toNat - blk.baseAddr.toNat
    let off := Int64.ofNat delta
    unfold inBlock at h
    rw [live] at h
    change (do
      guard (blk.baseAddr.toNat ≤ addr.toNat)
      guard (delta ≤ blk.size)
      guard (Mem.isAligned blk off align)
      pure (Val.ptr b off) : Option Val) = some v at h
    simp only [guard] at h
    split at h <;> try contradiction
    rename_i base
    split at h <;> try contradiction
    rename_i bound
    split at h <;> try contradiction
    rename_i aligned
    cases h
    have offset : off.toInt = (delta : Int) := Int64.toInt_ofNat_of_lt (by
      have := blk.sizeLt; change blk.size < 2^63 at this; omega)
    refine ⟨blk, off, rfl, rfl, ?_, aligned, ?_⟩
    · simp [Mem.inBounds, offset, bound]
    · simp only [Mem.addrOf, live, offset, Int.toNat_natCast, Int.natCast_nonneg, Int.ofNat_le,
        bound, decide_true, Bool.true_and, ↓reduceIte]
      congr 1
      apply UInt64.toNat_inj.mp
      change (blk.baseAddr.toNat + delta % 2^64) % 2^64 = addr.toNat
      have small := addr.toBitVec.isLt
      change addr.toNat < 2^64 at small
      rw [Nat.mod_eq_of_lt (by dsimp [delta]; omega : delta < 2^64),
        show blk.baseAddr.toNat + delta = addr.toNat by dsimp [delta]; omega, Nat.mod_eq_of_lt small]

private theorem recover_strict_ub {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {s t origin}
    (h : recover prog origin s = some t) : Sem.Step prog cfg ext s .ub := by
  unfold recover at h
  split at h <;> try contradiction
  apply Sem.Step.det_ub
  rename_i bits ty dst fs ctx mods env blks m os k
  split at h <;> try contradiction
  split at h <;> try contradiction
  rename_i el hptr
  by_cases hz : bits.toNat = 0
  · simp [hz, guard, failure, Alternative.failure] at h
  · change ((castVal m dst (.int .u64 bits)).map _).map _ = none
    simp [castVal, hptr, CTy.isVoid, CTy.intKind?, CTy.unqual, hz]

private theorem no_recovery {prog cfg ext s t} (safe : Sem.Safe prog cfg ext s)
    (reach : Star (Sem.Step prog cfg ext) s t) (origin : Origin) :
    recover prog origin t = none := by
  cases h : recover prog origin t with
  | none => rfl
  | some _ => exact False.elim (safe .ub (.tail reach (recover_strict_ub h)) rfl)

/-- Every trace of an already-safe strict call projects to the original execution, and
every original trace can run with provenance tracking enabled. -/
theorem reaches_iff {prog cfg ext s t} (safe : Sem.Safe prog cfg ext s) :
    Reaches prog cfg ext s t ↔ Star (Sem.Step prog cfg ext) s t := by
  constructor
  · rintro ⟨origin, path⟩
    have project {last : State} (steps : Star (Step prog cfg ext) (s, .untracked) last) :
        Star (Sem.Step prog cfg ext) s last.1 := by
      induction steps with
      | refl => exact .refl _
      | tail _ st ih =>
        cases st with
        | ordinary _ strict => exact .tail ih strict
        | cast h => rw [no_recovery safe ih _] at h; contradiction
    exact project path
  · intro path
    induction path with
    | refl => exact ⟨.untracked, .refl _⟩
    | tail prev st ih =>
      obtain ⟨origin, steps⟩ := ih
      exact ⟨_, .tail steps (.ordinary (no_recovery safe prev origin) st)⟩

theorem safe_of_strict {prog cfg ext s} (safe : Sem.Safe prog cfg ext s) :
    Safe prog cfg ext s := fun _ reachable => safe _ ((reaches_iff safe).mp reachable)

theorem terminates_of_strict {prog cfg ext s} (term : Sem.TerminatesSafely prog cfg ext s) :
    TerminatesSafely prog cfg ext s := by
  obtain ⟨safe, v, m, os, path⟩ := term
  exact ⟨safe_of_strict safe, v, m, os, (reaches_iff safe).mpr path⟩

/-- Execute one deterministic transition of the target model. -/
def detStep? (p : Prog) (cfg : PointerConfig) (s : LP64.State) : Option LP64.State :=
  match LP64.recover p s.2 s.1 with
  | some t => some (t, .untracked)
  | none => match stepDet p cfg s.1 with
    | some (.next t) => some (t, LP64.advance s.2 s.1)
    | _ => none

theorem detStep_of_recover {p origin s t} (cfg : PointerConfig) (h : recover p origin s = some t) :
    detStep? p cfg (s, origin) = some (t, .untracked) := by
  simp only [detStep?, h]

private theorem det_step {p cfg s t ext} (h : detStep? p cfg s = some t) : LP64.Step p cfg ext s t := by
  obtain ⟨s, origin⟩ := s
  unfold detStep? at h
  split at h <;> rename_i hr
  · cases h
    exact .cast hr
  · split at h <;> try contradiction
    rename_i hd
    cases h
    exact .ordinary hr (.det hd)

def runSteps? (p : Prog) (cfg : PointerConfig) : Nat → LP64.State → Option LP64.State
  | 0, s => some s
  | n + 1, s => (detStep? p cfg s).bind (runSteps? p cfg n)

theorem runSteps_cons {p cfg n s u t} (firstStep : detStep? p cfg s = some u)
    (rest : runSteps? p cfg n u = some t) : runSteps? p cfg (n + 1) s = some t := by
  simpa only [runSteps?, firstStep, Option.bind_some] using rest

theorem runSteps_snoc {p cfg n s u t} (path : runSteps? p cfg n s = some u)
    (lastStep : detStep? p cfg u = some t) : runSteps? p cfg (n + 1) s = some t := by
  induction n generalizing s with
  | zero => cases path; exact runSteps_cons lastStep rfl
  | succ n ih =>
    cases hd : detStep? p cfg s with
    | none => simp [runSteps?, hd] at path
    | some next => exact runSteps_cons hd (ih (by simpa only [runSteps?, hd, Option.bind_some] using path))

theorem runSteps_sound {p cfg ext s t} (n : Nat) (h : runSteps? p cfg n s = some t) :
    Star (LP64.Step p cfg ext) s t := by
  induction n generalizing s with
  | zero => cases h; exact .refl _
  | succ n ih =>
    simp only [runSteps?] at h
    cases hd : detStep? p cfg s with
    | none => rw [hd] at h; contradiction
    | some next => exact star_head (det_step hd) (ih (by simpa only [hd, Option.bind_some] using h))

private theorem strict_next_unique {p cfg ext s t u}
    (hd : stepDet p cfg s = some (.next t)) (step : Sem.Step p cfg ext s u) : u = t := by
  cases step with
  | det h => rw [hd] at h; cases h; rfl
  | det_ub h | readUndefInt h | strLit h | localDecl h | localDecl_ub h
  | call_internal h | call_internal_ub h | call_ext h | call_ext_ub h => rw [hd] at h; cases h

private theorem det_next_unique {p cfg ext s t u}
    (hd : detStep? p cfg s = some t) (step : Step p cfg ext s u) : u = t := by
  cases step with
  | cast hr => simpa only [detStep?, hr, Option.some.injEq] using hd
  | ordinary hr st =>
    simp only [detStep?, hr] at hd
    split at hd <;> try contradiction
    rename_i hs
    cases hd
    exact Prod.ext (strict_next_unique hs st) rfl

theorem runSteps_safe {p cfg ext s t} (n : Nat) (h : runSteps? p cfg n s = some t)
    (finish : ¬ t.1.isUB) : SafeSteps p cfg ext t n s := by
  induction n generalizing s with
  | zero => cases h; exact ⟨rfl, finish⟩
  | succ n ih =>
    cases hd : detStep? p cfg s with
    | none => simp [runSteps?, hd] at h
    | some u =>
      have safe : ¬ s.1.isUB := by
        obtain ⟨s, origin⟩ := s
        cases s <;> simp only [RunState.isUB, Bool.false_eq_true, not_false_eq_true] <;> exact nomatch hd
      exact ⟨safe, ⟨u, det_step hd⟩, fun v hv => (det_next_unique hd hv) ▸
        ih (by simpa only [runSteps?, hd, Option.bind_some] using h)⟩

end C99.LP64

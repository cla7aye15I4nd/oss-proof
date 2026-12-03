import C99.Threads
import C99.Proof.WP

/-! The scheduled thread takes exactly one C step. For a single thread, the
scheduler and the ordinary semantics have exactly the same finite executions. -/

namespace C99.Sem

open Machine

@[simp] theorem suspend_resume (s : RunState) (m : Mem) :
    (ThreadControl.suspend s).resume (threadMemory s m) = s := by
  cases s <;> rfl

@[simp] theorem ThreadPool.resume_afterStep {ι : Type} [DecidableEq ι]
    (pool : ThreadPool ι) (i : ι) (out : RunState) :
    ((pool.afterStep i out).threads i).resume (pool.afterStep i out).memory = out := by
  simp [afterStep]

def ThreadPool.singleState (pool : ThreadPool Unit) : RunState :=
  (pool.threads ()).resume pool.memory

theorem ThreadPool.single_prefix {p cfg ext} {start finish : ThreadPool Unit}
    (steps : Star (ThreadPool.Step p cfg ext) start finish) :
    Star (Sem.Step p cfg ext) start.singleState finish.singleState := by
  induction steps with
  | refl => exact .refl _
  | tail past tick ih =>
    cases tick with
    | run i out one =>
      cases i
      simpa [singleState] using Star.tail ih one

theorem ThreadPool.lift_single_prefix {p cfg ext} (start : ThreadPool Unit) {s : RunState}
    (steps : Star (Sem.Step p cfg ext) start.singleState s) :
    ∃ finish, Star (ThreadPool.Step p cfg ext) start finish ∧ finish.singleState = s := by
  induction steps with
  | refl => exact ⟨start, .refl _, rfl⟩
  | tail past tick ih =>
    obtain ⟨pool, schedule, rfl⟩ := ih
    exact ⟨_, .tail schedule (.run pool () _ tick), pool.resume_afterStep () _⟩

/-- Applying any per-step invariant is sufficient even with arbitrarily many
preemptions. Each invocation must prove preservation for actual C transitions. -/
theorem ThreadPool.prefix_invariant {ι : Type} [DecidableEq ι] {p cfg ext}
    {I : ThreadPool ι → Prop} {start finish : ThreadPool ι} (initial : I start)
    (preserve : ∀ pool i out, I pool →
      Sem.Step p cfg ext ((pool.threads i).resume pool.memory) out → I (pool.afterStep i out))
    (run : Star (ThreadPool.Step p cfg ext) start finish) : I finish := by
  induction run with
  | refl => exact initial
  | tail _ tick ih =>
    cases tick with
    | run i out one => exact preserve _ i out ih one

/-- A finite call whose next control state is independent of the memory supplied
when it resumes. Every permitted step preserves that memory. -/
inductive MemoryIndependentReturn (p : Prog) (cfg : PointerConfig) (ext : ExtHandler)
    (v : Val) : ThreadControl → Prop where
  | done (os) : MemoryIndependentReturn p cfg ext v (.returned v os)
  | tick {c e bs os k next}
      (enabled : ∀ m, Sem.Step p cfg ext (.running c e bs m os k) (next.resume m))
      (only : ∀ m out, Sem.Step p cfg ext (.running c e bs m os k) out → out = next.resume m)
      (rest : MemoryIndependentReturn p cfg ext v next) :
      MemoryIndependentReturn p cfg ext v (.running c e bs os k)

namespace MemoryIndependentReturn

private theorem unique_next {p cfg ext s t u}
    (h : stepDet p cfg s = some (.next t)) (one : Sem.Step p cfg ext s u) : u = t := by
  cases one with
  | det hd => rw [h] at hd; cases hd; rfl
  | det_ub hd | readUndefInt hd | strLit hd | localDecl hd | localDecl_ub hd
  | call_internal hd | call_internal_ub hd | call_ext hd | call_ext_ub hd => rw [h] at hd; cases hd

theorem det_running {p cfg ext v c e bs os k c' e' bs' os' k'}
    (h : ∀ m, stepDet p cfg (.running c e bs m os k) =
      some (.next (.running c' e' bs' m os' k')))
    (rest : MemoryIndependentReturn p cfg ext v (.running c' e' bs' os' k')) :
    MemoryIndependentReturn p cfg ext v (.running c e bs os k) :=
  .tick (next := .running c' e' bs' os' k') (fun m => .det (h m))
    (fun m _ one => unique_next (h m) one) rest

theorem det_return {p cfg ext v c e bs os k os'}
    (h : ∀ m, stepDet p cfg (.running c e bs m os k) = some (.next (.returned v m os'))) :
    MemoryIndependentReturn p cfg ext v (.running c e bs os k) :=
  .tick (next := .returned v os') (fun m => .det (h m))
    (fun m _ one => unique_next (h m) one) (.done os')

/-- An internal call with no arguments creates no parameter blocks. -/
theorem call_no_parameters {p cfg ext v} {sym : String} {fn : FnDef} {ty env os}
    (found : p.fns sym = some fn) (compatible : internalCallCompatible ty fn = true) (params : fn.params = []) (fixed : fn.variadic = false)
    (rest : MemoryIndependentReturn p cfg ext v
      (.running (.stmt fn.body) (p.fnStatics sym ++ p.globalEnv) [] os
        (.callFrame env [] fn.retTy fn.body [] .returnVal (.stop fn.retTy)))) :
    MemoryIndependentReturn p cfg ext v
      (.running (.expr (.ret (.rval (.fnPtr sym) ty) [.callFnF []]) .returnVal [])
        env [] os (.stop fn.retTy)) := by
  apply MemoryIndependentReturn.tick (next := .running (.stmt fn.body) _ [] os _) _ _ rest
  · intro m
    apply Sem.Step.call_internal (base := fun _ => 0) (coerced := []) rfl found
    · simp [coerceInternalArgs, compatible, params, fixed, coerceCallArgs]
    · simp [params]
  · intro m out one
    have hd : stepDet p cfg (.running
        (.expr (.ret (.rval (.fnPtr sym) ty) [.callFnF []]) .returnVal []) env [] m os (.stop fn.retTy)) =
        some (.callFn sym ty [] [] .returnVal env [] m os (.stop fn.retTy)) := rfl
    cases one with
    | call_internal hdet hf hc hp =>
      rw [hd] at hdet; cases hdet
      rw [found] at hf; cases hf
      simp [params] at hp
      obtain ⟨rfl, rfl, rfl⟩ := hp
      rfl
    | call_internal_ub hdet hf hbad =>
      rw [hd] at hdet; cases hdet; rw [found] at hf; cases hf
      exact False.elim (hbad [] (fun _ => 0) (p.fnStatics sym ++ p.globalEnv) [] m
        (by simp [coerceInternalArgs, compatible, params, fixed, coerceCallArgs]) (by simp [params]))
    | call_ext hdet hnone | call_ext_ub hdet hnone =>
      rw [hd] at hdet; cases hdet; rw [found] at hnone; cases hnone
    | det hdet | det_ub hdet | readUndefInt hdet | strLit hdet | localDecl hdet | localDecl_ub hdet =>
      rw [hd] at hdet; cases hdet

/-- Other threads may change any memory between instructions. For a call with a
memory-independent path, scheduling its next instruction preserves the current
memory and its returned value is fixed. -/
theorem scheduled {ι : Type} [DecidableEq ι] {p cfg ext v} {i : ι} {start finish : ThreadPool ι}
    (entry : MemoryIndependentReturn p cfg ext v (start.threads i))
    (steps : Star (ThreadPool.Step p cfg ext) start finish) :
    MemoryIndependentReturn p cfg ext v (finish.threads i) := by
  refine ThreadPool.prefix_invariant (I := fun pool => MemoryIndependentReturn p cfg ext v (pool.threads i))
    entry ?_ steps
  intro pool j out valid one
  by_cases sel : i = j
  · subst j
    simp only [ThreadPool.afterStep, ite_true]
    generalize heq : pool.threads i = t at valid one
    cases valid with
    | done => exact False.elim (C99.Proof.step_not_returned one)
    | @tick _ _ _ _ _ next _ only rest =>
      rw [only _ _ one]
      cases next <;> exact rest
  · simpa [ThreadPool.afterStep, sel] using valid

theorem no_ub {p cfg ext v t} (h : MemoryIndependentReturn p cfg ext v t) : t ≠ .ub := by
  cases h <;> intro eq <;> cases eq

theorem result_eq {p cfg ext v ret os} (h : MemoryIndependentReturn p cfg ext v (.returned ret os)) :
    ret = v := by cases h; rfl

theorem step_memory {p cfg ext v t m out} (h : MemoryIndependentReturn p cfg ext v t)
    (one : Sem.Step p cfg ext (t.resume m) out) : threadMemory out m = m := by
  cases h with
  | done => exact False.elim (C99.Proof.step_not_returned one)
  | @tick _ _ _ _ _ next _ only _ =>
    rw [only _ _ one]
    cases next <;> rfl

end MemoryIndependentReturn

/-! ## Access Footprint Algebra & C11 Data-Race Freedom (`DRFSafe`) -/

namespace AccessFootprint

/-- Pointwise inclusion of memory access footprints. -/
def Subset (f1 f2 : AccessFootprint) : Prop :=
  (∀ b o, f1.reads b o → f2.reads b o) ∧
  (∀ b o, f1.writes b o → f2.writes b o) ∧
  (∀ b, f1.frees b → f2.frees b)

/-- A footprint is read-only if it performs no byte writes and no block deallocations. -/
def IsReadOnly (f : AccessFootprint) : Prop :=
  (∀ b o, ¬ f.writes b o) ∧ (∀ b, ¬ f.frees b)

theorem Subset.refl (f : AccessFootprint) : f.Subset f :=
  ⟨fun _ _ h => h, fun _ _ h => h, fun _ h => h⟩

theorem Subset.trans {f1 f2 f3 : AccessFootprint} (h12 : f1.Subset f2) (h23 : f2.Subset f3) :
    f1.Subset f3 :=
  ⟨fun b o h => h23.1 b o (h12.1 b o h),
   fun b o h => h23.2.1 b o (h12.2.1 b o h),
   fun b h => h23.2.2 b (h12.2.2 b h)⟩

theorem Subset.empty (f : AccessFootprint) : AccessFootprint.empty.Subset f :=
  ⟨fun _ _ h => False.elim h, fun _ _ h => False.elim h, fun _ h => False.elim h⟩

theorem Subset.union_left (f1 f2 : AccessFootprint) : f1.Subset (f1.union f2) :=
  ⟨fun _ _ h => .inl h, fun _ _ h => .inl h, fun _ h => .inl h⟩

theorem Subset.union_right (f1 f2 : AccessFootprint) : f2.Subset (f1.union f2) :=
  ⟨fun _ _ h => .inr h, fun _ _ h => .inr h, fun _ h => .inr h⟩

theorem touchesBlock_mono {f1 f2 : AccessFootprint} (hsub : f1.Subset f2) {b : BlockId}
    (ht : f1.touchesBlock b) : f2.touchesBlock b := by
  rcases ht with ⟨o, hr⟩ | ⟨o, hw⟩ | hf
  · exact .inl ⟨o, hsub.1 b o hr⟩
  · exact .inr (.inl ⟨o, hsub.2.1 b o hw⟩)
  · exact .inr (.inr (hsub.2.2 b hf))

theorem racesWith_mono {f1 f1' f2 f2' : AccessFootprint}
    (h1 : f1.Subset f1') (h2 : f2.Subset f2') (hr : f1.racesWith f2) :
    f1'.racesWith f2' := by
  rcases hr with ⟨b, o, ⟨hw1, hrw2⟩ | ⟨hw2, hrw1⟩⟩ | ⟨b, ⟨hf1, ht2⟩ | ⟨hf2, ht1⟩⟩
  · refine .inl ⟨b, o, .inl ⟨h1.2.1 b o hw1, ?_⟩⟩
    rcases hrw2 with hr2 | hw2
    · exact .inl (h2.1 b o hr2)
    · exact .inr (h2.2.1 b o hw2)
  · refine .inl ⟨b, o, .inr ⟨h2.2.1 b o hw2, ?_⟩⟩
    rcases hrw1 with hr1 | hw1
    · exact .inl (h1.1 b o hr1)
    · exact .inr (h1.2.1 b o hw1)
  · exact .inr ⟨b, .inl ⟨h1.2.2 b hf1, touchesBlock_mono h2 ht2⟩⟩
  · exact .inr ⟨b, .inr ⟨h2.2.2 b hf2, touchesBlock_mono h1 ht1⟩⟩

theorem racesWith_symm {f1 f2 : AccessFootprint} (h : f1.racesWith f2) : f2.racesWith f1 := by
  rcases h with ⟨b, o, h12 | h21⟩ | ⟨b, h12 | h21⟩
  · exact .inl ⟨b, o, .inr h12⟩
  · exact .inl ⟨b, o, .inl h21⟩
  · exact .inr ⟨b, .inr h12⟩
  · exact .inr ⟨b, .inl h21⟩

theorem racesWith_comm (f1 f2 : AccessFootprint) : f1.racesWith f2 ↔ f2.racesWith f1 :=
  ⟨racesWith_symm, racesWith_symm⟩

@[simp] theorem touchesBlock_empty (b : BlockId) : ¬ AccessFootprint.empty.touchesBlock b := by
  rintro (⟨_, h⟩ | ⟨_, h⟩ | h) <;> exact h

@[simp] theorem racesWith_empty_left (f : AccessFootprint) : ¬ AccessFootprint.empty.racesWith f := by
  rintro (⟨_, _, ⟨h, _⟩ | ⟨_, h | h⟩⟩ | ⟨_, ⟨h, _⟩ | ⟨_, ht⟩⟩)
  · exact h
  · exact h
  · exact h
  · exact h
  · exact touchesBlock_empty _ ht

@[simp] theorem racesWith_empty_right (f : AccessFootprint) : ¬ f.racesWith AccessFootprint.empty :=
  fun h => racesWith_empty_left f (racesWith_symm h)

theorem touchesBlock_union (f1 f2 : AccessFootprint) (b : BlockId) :
    (f1.union f2).touchesBlock b ↔ f1.touchesBlock b ∨ f2.touchesBlock b := by
  constructor
  · rintro (⟨o, h1 | h2⟩ | ⟨o, h1 | h2⟩ | h1 | h2)
    · exact .inl (.inl ⟨o, h1⟩)
    · exact .inr (.inl ⟨o, h2⟩)
    · exact .inl (.inr (.inl ⟨o, h1⟩))
    · exact .inr (.inr (.inl ⟨o, h2⟩))
    · exact .inl (.inr (.inr h1))
    · exact .inr (.inr (.inr h2))
  · rintro (h1 | h2)
    · exact touchesBlock_mono (Subset.union_left f1 f2) h1
    · exact touchesBlock_mono (Subset.union_right f1 f2) h2

theorem racesWith_union_left (f1 f2 f3 : AccessFootprint) :
    (f1.union f2).racesWith f3 ↔ f1.racesWith f3 ∨ f2.racesWith f3 := by
  constructor
  · intro h
    rcases h with ⟨b, o, ⟨hw1 | hw2, hrw3⟩ | ⟨hw3, (hr1 | hr2) | (hw1 | hw2)⟩⟩ |
                  ⟨b, ⟨hf1 | hf2, ht3⟩ | ⟨hf3, ht12⟩⟩
    · exact .inl (.inl ⟨b, o, .inl ⟨hw1, hrw3⟩⟩)
    · exact .inr (.inl ⟨b, o, .inl ⟨hw2, hrw3⟩⟩)
    · exact .inl (.inl ⟨b, o, .inr ⟨hw3, .inl hr1⟩⟩)
    · exact .inr (.inl ⟨b, o, .inr ⟨hw3, .inl hr2⟩⟩)
    · exact .inl (.inl ⟨b, o, .inr ⟨hw3, .inr hw1⟩⟩)
    · exact .inr (.inl ⟨b, o, .inr ⟨hw3, .inr hw2⟩⟩)
    · exact .inl (.inr ⟨b, .inl ⟨hf1, ht3⟩⟩)
    · exact .inr (.inr ⟨b, .inl ⟨hf2, ht3⟩⟩)
    · rcases (touchesBlock_union f1 f2 b).mp ht12 with ht1 | ht2
      · exact .inl (.inr ⟨b, .inr ⟨hf3, ht1⟩⟩)
      · exact .inr (.inr ⟨b, .inr ⟨hf3, ht2⟩⟩)
  · rintro (h1 | h2)
    · exact racesWith_mono (Subset.union_left f1 f2) (Subset.refl f3) h1
    · exact racesWith_mono (Subset.union_right f1 f2) (Subset.refl f3) h2

theorem racesWith_union_right (f1 f2 f3 : AccessFootprint) :
    f1.racesWith (f2.union f3) ↔ f1.racesWith f2 ∨ f1.racesWith f3 := by
  rw [racesWith_comm, racesWith_union_left, racesWith_comm f2, racesWith_comm f3]

theorem racesWith_unionList_left (fs : List AccessFootprint) (g : AccessFootprint) :
    (AccessFootprint.unionList fs).racesWith g ↔ ∃ f ∈ fs, f.racesWith g := by
  induction fs with
  | nil => simp [unionList]
  | cons hd tl ih =>
    simp only [unionList, racesWith_union_left, ih, List.mem_cons, exists_eq_or_imp]

theorem racesWith_unionList_right (g : AccessFootprint) (fs : List AccessFootprint) :
    g.racesWith (AccessFootprint.unionList fs) ↔ ∃ f ∈ fs, g.racesWith f := by
  rw [racesWith_comm, racesWith_unionList_left]
  exact exists_congr fun f => and_congr_right fun _ => racesWith_comm f g

theorem isReadOnly_empty : AccessFootprint.empty.IsReadOnly :=
  ⟨fun _ _ h => h, fun _ h => h⟩

theorem isReadOnly_readRange (b off n : Nat) : (AccessFootprint.readRange b off n).IsReadOnly :=
  ⟨fun _ _ h => h, fun _ h => h⟩

theorem isReadOnly_union {f1 f2 : AccessFootprint} (h1 : f1.IsReadOnly) (h2 : f2.IsReadOnly) :
    (f1.union f2).IsReadOnly :=
  ⟨fun b o hw => hw.elim (h1.1 b o) (h2.1 b o),
   fun b hf => hf.elim (h1.2 b) (h2.2 b)⟩

/-- Two read-only footprints never data-race (arbitrary concurrent reading is C11 DRF). -/
theorem not_racesWith_of_readOnly {f1 f2 : AccessFootprint}
    (h1 : f1.IsReadOnly) (h2 : f2.IsReadOnly) : ¬ f1.racesWith f2 := by
  rintro (⟨b, o, ⟨hw1, _⟩ | ⟨hw2, _⟩⟩ | ⟨b, ⟨hf1, _⟩ | ⟨hf2, _⟩⟩)
  · exact h1.1 b o hw1
  · exact h2.1 b o hw2
  · exact h1.2 b hf1
  · exact h2.2 b hf2

theorem racesWith_writeRange_readRange {b o1 n1 o2 n2 off : Nat}
    (h1 : o1 ≤ off ∧ off < o1 + n1) (h2 : o2 ≤ off ∧ off < o2 + n2) :
    (AccessFootprint.writeRange b o1 n1).racesWith (AccessFootprint.readRange b o2 n2) :=
  .inl ⟨b, off, .inl ⟨⟨rfl, h1⟩, .inl ⟨rfl, h2⟩⟩⟩

theorem racesWith_writeRange_writeRange {b o1 n1 o2 n2 off : Nat}
    (h1 : o1 ≤ off ∧ off < o1 + n1) (h2 : o2 ≤ off ∧ off < o2 + n2) :
    (AccessFootprint.writeRange b o1 n1).racesWith (AccessFootprint.writeRange b o2 n2) :=
  .inl ⟨b, off, .inl ⟨⟨rfl, h1⟩, .inr ⟨rfl, h2⟩⟩⟩

theorem racesWith_freeBlock_readRange {b o n : Nat} (hn : 0 < n) :
    (AccessFootprint.freeBlock b).racesWith (AccessFootprint.readRange b o n) :=
  .inr ⟨b, .inl ⟨rfl, .inl ⟨o, rfl, Nat.le_refl o, by omega⟩⟩⟩

theorem racesWith_freeBlock_writeRange {b o n : Nat} (hn : 0 < n) :
    (AccessFootprint.freeBlock b).racesWith (AccessFootprint.writeRange b o n) :=
  .inr ⟨b, .inl ⟨rfl, .inr (.inl ⟨o, rfl, Nat.le_refl o, by omega⟩)⟩⟩

theorem racesWith_freeBlock_freeBlock (b : BlockId) :
    (AccessFootprint.freeBlock b).racesWith (AccessFootprint.freeBlock b) :=
  .inr ⟨b, .inl ⟨rfl, .inr (.inr rfl)⟩⟩

end AccessFootprint

@[simp] theorem stepFootprint_returned (p : Prog) (cfg : PointerConfig)
    (v : Val) (m : Mem) (os : OSState) :
    stepFootprint p cfg (.returned v m os) = .empty := rfl

@[simp] theorem stepFootprint_ub (p : Prog) (cfg : PointerConfig) :
    stepFootprint p cfg .ub = .empty := rfl

/-- Lift any step-preserved pool invariant guaranteeing UB-freedom and absence of
immediate data races to full C11 Data-Race Freedom (`ThreadPool.DRFSafe`). -/
theorem ThreadPool.drf_of_invariant {ι : Type} [DecidableEq ι] {p cfg ext}
    {I : ThreadPool ι → Prop} {start : ThreadPool ι}
    (initial : I start)
    (preserve : ∀ pool i out, I pool →
      Sem.Step p cfg ext ((pool.threads i).resume pool.memory) out → I (pool.afterStep i out))
    (safe : ∀ pool, I pool → (∀ i, pool.threads i ≠ .ub) ∧ ¬ ThreadPool.HasDataRace p cfg pool) :
    ThreadPool.DRFSafe p cfg ext start :=
  fun _ run => safe _ (ThreadPool.prefix_invariant initial preserve run)

/-- C11 DRF strictly strengthens interleaving UB-freedom. -/
theorem ThreadPool.drf_implies_no_ub {ι : Type} [DecidableEq ι] {p cfg ext}
    {start finish : ThreadPool ι}
    (hdrf : ThreadPool.DRFSafe p cfg ext start)
    (run : Star (ThreadPool.Step p cfg ext) start finish) :
    ∀ i, finish.threads i ≠ .ub :=
  (hdrf finish run).1

theorem ThreadPool.drf_implies_no_race {ι : Type} [DecidableEq ι] {p cfg ext}
    {start finish : ThreadPool ι}
    (hdrf : ThreadPool.DRFSafe p cfg ext start)
    (run : Star (ThreadPool.Step p cfg ext) start finish) :
    ¬ ThreadPool.HasDataRace p cfg finish :=
  (hdrf finish run).2

theorem ThreadPool.not_drf_of_hasDataRace {ι : Type} [DecidableEq ι] {p cfg ext}
    {start : ThreadPool ι} (hr : ThreadPool.HasDataRace p cfg start) :
    ¬ ThreadPool.DRFSafe p cfg ext start :=
  fun hdrf => (hdrf start (.refl start)).2 hr

end C99.Sem

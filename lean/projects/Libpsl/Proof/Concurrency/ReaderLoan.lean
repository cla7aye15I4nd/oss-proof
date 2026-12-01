import C99.Proof.Threads
import C99.Spec
import Libpsl.Contract

/-! A source-level scheduler frame for readers.  A loan is a set of blocks the
reader may observe while suspended.  It can contain a heap context, static or
global input, and reader-private stack blocks.  Every scheduled transition must
frame the live loan; the theorem below lifts that condition through any finite
number of preemptions. -/

namespace Libpsl.Proof

open C99 Machine C99.Sem C99.Spec

/-- The source-visible footprint of a counter getter.  `context` is the caller's
context object (which may be heap, stack, or global storage), `counterGlobal`
is the corresponding built-in counter, and `readerStack` records any private
stack blocks the suspended invocation uses.  The caller supplies these IDs from
the actual call state; no storage class is assumed for the context. -/
structure CounterReaderLoan where
  context : BlockId
  counterGlobal : BlockId
  readerStack : List BlockId

/-- The loaned blocks that exist in `before` have exactly the same block records
in `after`.  Requiring liveness avoids vacuous protection of freed sources. -/
def LoanStable (loan : BlockSet) (before after : Mem) : Prop :=
  ∀ b, loan b → before.blocks b ≠ none → after.blocks b = before.blocks b

/-- Blocks in a suspended reader's private C call stack.  The set is derived
from the actual thread control and therefore changes when that reader allocates
or pops a frame. -/
def ReaderStackBlocks (thread : ThreadControl) : BlockSet :=
  fun b => match thread with
    | .running _ _ stack _ _ => b ∈ stack
    | .returned _ _ | .ub => False

def ThreadPool.PeerStep {ι : Type} [DecidableEq ι]
    (p : Prog) (cfg : PointerConfig) (ext : ExtHandler) (reader : ι)
    (before after : ThreadPool ι) : Prop :=
  ∃ pool peer out, before = pool ∧ peer ≠ reader ∧
    Sem.Step p cfg ext ((pool.threads peer).resume pool.memory) out ∧
    after = pool.afterStep peer out

private theorem loan_stable_trans {loan : BlockSet} {a b c : Mem}
    (ab : LoanStable loan a b) (bc : LoanStable loan b c) :
    LoanStable loan a c := by
  intro bid hloan alive
  have hab := ab bid hloan alive
  have hbc := bc bid hloan (by rw [hab]; exact alive)
  rw [hbc, hab]

/-- While the reader is suspended, its private stack identity stays fixed and
all of its live stack blocks retain their exact records across arbitrary peer
steps.  The reader itself may allocate or pop those blocks between such peer
segments; restart this theorem from the resulting thread control. -/
theorem ThreadPool.reader_stack_stable_during_peers {ι : Type} [DecidableEq ι]
    {p : Prog} {cfg : PointerConfig} {ext : ExtHandler} {reader : ι}
    {start finish : ThreadPool ι}
    (frame : ∀ (pool : ThreadPool ι) (peer : ι) (out : RunState),
      peer ≠ reader →
      Sem.Step p cfg ext ((pool.threads peer).resume pool.memory) out →
      LoanStable (ReaderStackBlocks (pool.threads reader)) pool.memory
        (threadMemory out pool.memory))
    (run : Star (ThreadPool.PeerStep p cfg ext reader) start finish) :
    finish.threads reader = start.threads reader ∧
      LoanStable (ReaderStackBlocks (start.threads reader)) start.memory finish.memory := by
  induction run with
  | refl => exact ⟨rfl, fun _ _ _ => rfl⟩
  | tail past tick ih =>
    rcases tick with ⟨pool, peer, out, hpool, different, actual, hfinish⟩
    have hpoolReader : pool.threads reader = start.threads reader := by
      rw [← hpool]
      exact ih.1
    have hstep := frame pool peer out different actual
    have hnot : reader ≠ peer := Ne.symm different
    have hreader : (pool.afterStep peer out).threads reader = pool.threads reader := by
      simp [ThreadPool.afterStep, hnot]
    have hstable : LoanStable (ReaderStackBlocks (start.threads reader))
        start.memory pool.memory := by
      rw [← hpool]
      exact ih.2
    have hmiddle : LoanStable (ReaderStackBlocks (start.threads reader))
        pool.memory (threadMemory out pool.memory) := by
      simpa [hpoolReader] using hstep
    rw [hfinish]
    exact ⟨hreader.trans hpoolReader, loan_stable_trans hstable hmiddle⟩

/-- Core reads depend only on the selected block record.  This is the bridge from
block loans to equality of the projected C field reads used by the getters. -/
theorem readVal_eq_of_block_eq (tags : TypeEnv) {before after : Mem}
    {b : BlockId} (off : Int64) (ty : CTy)
    (same : before.blocks b = after.blocks b) :
    Sem.readVal tags before b off ty = Sem.readVal tags after b off ty := by
  unfold Sem.readVal
  simp [same, Mem.readBytes]

/-- A projected structure field read has the same value while its containing
block is loan-stable. -/
theorem field_read_eq_of_block_eq (tags : TypeEnv) {before after : Mem}
    {b : BlockId} {off : Int64} {ty : CTy} (name : String)
    (same : before.blocks b = after.blocks b) :
  Libpsl.Contract.field? tags before (.ptr b off) ty name =
      Libpsl.Contract.field? tags after (.ptr b off) ty name := by
  unfold Libpsl.Contract.field?
  cases hl : fieldLayout? tags ty name with
  | none => rfl
  | some layout =>
    cases layout with
    | mk foff fty =>
      exact readVal_eq_of_block_eq tags (Int64.ofInt (off.toInt + foff)) fty same

theorem natField_read_eq_of_block_eq (tags : TypeEnv) {before after : Mem}
    {b : BlockId} {off : Int64} {ty : CTy} (name : String)
    (same : before.blocks b = after.blocks b) :
    Libpsl.Contract.natField? tags before (.ptr b off) ty name =
      Libpsl.Contract.natField? tags after (.ptr b off) ty name := by
  unfold Libpsl.Contract.natField?
  rw [field_read_eq_of_block_eq tags name same]

/-- The loaded-context precondition provides the context block; a live loan on
that block stabilizes precisely the `dafsa` and count observations used by the
three getter bodies.  The wider context validation stays an entry obligation. -/
theorem loaded_suffix_observations_stable (tags : TypeEnv) {before after : Mem}
    {cb : BlockId} (loaded : Libpsl.Contract.loadedContextValid tags before (.ptr cb 0))
    (stable : LoanStable (fun b => b = cb) before after) :
    Libpsl.Contract.field? tags before (.ptr cb 0) Libpsl.Contract.ctxTy "dafsa" =
      Libpsl.Contract.field? tags after (.ptr cb 0) Libpsl.Contract.ctxTy "dafsa" ∧
    Libpsl.Contract.natField? tags before (.ptr cb 0) Libpsl.Contract.ctxTy "nsuffixes" =
      Libpsl.Contract.natField? tags after (.ptr cb 0) Libpsl.Contract.ctxTy "nsuffixes" := by
  obtain ⟨ob, blk, hp, hblock, _, _, _⟩ := loaded.1
  have heq : cb = ob := by injection hp
  have hsame : before.blocks cb = after.blocks cb := by
    have hlive : before.blocks cb ≠ none := by rw [heq, hblock]; simp
    exact (stable cb rfl hlive).symm
  exact ⟨field_read_eq_of_block_eq tags "dafsa" hsame,
    natField_read_eq_of_block_eq tags "nsuffixes" hsame⟩

theorem loaded_exception_observations_stable (tags : TypeEnv) {before after : Mem}
    {cb : BlockId} (loaded : Libpsl.Contract.loadedContextValid tags before (.ptr cb 0))
    (stable : LoanStable (fun b => b = cb) before after) :
    Libpsl.Contract.field? tags before (.ptr cb 0) Libpsl.Contract.ctxTy "dafsa" =
      Libpsl.Contract.field? tags after (.ptr cb 0) Libpsl.Contract.ctxTy "dafsa" ∧
    Libpsl.Contract.natField? tags before (.ptr cb 0) Libpsl.Contract.ctxTy "nexceptions" =
      Libpsl.Contract.natField? tags after (.ptr cb 0) Libpsl.Contract.ctxTy "nexceptions" := by
  obtain ⟨ob, blk, hp, hblock, _, _, _⟩ := loaded.1
  have heq : cb = ob := by injection hp
  have hsame : before.blocks cb = after.blocks cb := by
    have hlive : before.blocks cb ≠ none := by rw [heq, hblock]; simp
    exact (stable cb rfl hlive).symm
  exact ⟨field_read_eq_of_block_eq tags "dafsa" hsame,
    natField_read_eq_of_block_eq tags "nexceptions" hsame⟩

theorem loaded_wildcard_observations_stable (tags : TypeEnv) {before after : Mem}
    {cb : BlockId} (loaded : Libpsl.Contract.loadedContextValid tags before (.ptr cb 0))
    (stable : LoanStable (fun b => b = cb) before after) :
    Libpsl.Contract.field? tags before (.ptr cb 0) Libpsl.Contract.ctxTy "dafsa" =
      Libpsl.Contract.field? tags after (.ptr cb 0) Libpsl.Contract.ctxTy "dafsa" ∧
    Libpsl.Contract.natField? tags before (.ptr cb 0) Libpsl.Contract.ctxTy "nwildcards" =
      Libpsl.Contract.natField? tags after (.ptr cb 0) Libpsl.Contract.ctxTy "nwildcards" := by
  obtain ⟨ob, blk, hp, hblock, _, _, _⟩ := loaded.1
  have heq : cb = ob := by injection hp
  have hsame : before.blocks cb = after.blocks cb := by
    have hlive : before.blocks cb ≠ none := by rw [heq, hblock]; simp
    exact (stable cb rfl hlive).symm
  exact ⟨field_read_eq_of_block_eq tags "dafsa" hsame,
    natField_read_eq_of_block_eq tags "nwildcards" hsame⟩

/-- A transition frames the reader's live source and private stack blocks when
its write set is disjoint from the loan. -/
theorem frame_preserves_loan {loan writes : BlockSet} {before after : Mem}
    (frame : FramePreserved before after writes)
    (disjoint : ∀ b, loan b → ¬ writes b) :
    LoanStable loan before after := by
  intro b hloan hlive
  have hsome : (before.blocks b).isSome = true := by
    cases hb : before.blocks b <;> simp_all
  exact frame.1 b hsome (disjoint b hloan)

def CounterReaderLoan.blocks (loan : CounterReaderLoan) : BlockSet :=
  fun b => b = loan.context ∨ b = loan.counterGlobal ∨ b ∈ loan.readerStack

theorem counter_reader_frame {loan : CounterReaderLoan} {writes : BlockSet}
    {before after : Mem}
    (frame : FramePreserved before after writes)
    (disjoint : ∀ b, loan.blocks b → ¬ writes b) :
    LoanStable loan.blocks before after :=
  frame_preserves_loan frame disjoint

/-- The observation loan retains each source block independently; this is useful
for deriving stability of the context record, its built-in global, and the
reader's stack frame without imposing a heap-only assumption. -/
theorem counter_reader_blocks_stable {loan : CounterReaderLoan} {before after : Mem}
    (stable : LoanStable loan.blocks before after)
    (aliveContext : before.blocks loan.context ≠ none)
    (aliveGlobal : before.blocks loan.counterGlobal ≠ none)
    (aliveStack : ∀ b, b ∈ loan.readerStack → before.blocks b ≠ none) :
    after.blocks loan.context = before.blocks loan.context ∧
    after.blocks loan.counterGlobal = before.blocks loan.counterGlobal ∧
    ∀ b, b ∈ loan.readerStack → after.blocks b = before.blocks b := by
  refine ⟨stable _ (Or.inl rfl) aliveContext,
    stable _ (Or.inr (Or.inl rfl)) aliveGlobal, ?_⟩
  intro b hmem
  exact stable b (Or.inr (Or.inr hmem)) (aliveStack b hmem)

theorem counter_context_loan_stable {loan : CounterReaderLoan} {before after : Mem}
    (stable : LoanStable loan.blocks before after)
    (context : before.blocks loan.context ≠ none) :
    LoanStable (fun b => b = loan.context) before after := by
  intro b hb alive
  subst b
  exact stable loan.context (Or.inl rfl) context

/-- If each actual scheduled C transition preserves the live loan, arbitrary
finite interleavings preserve it.  This theorem deliberately leaves the loan
and per-transition write/frame obligation visible to the caller. -/
theorem ThreadPool.loan_invariant {ι : Type} [DecidableEq ι]
    {p : Prog} {cfg : PointerConfig} {ext : ExtHandler} {loan : BlockSet}
    {start finish : ThreadPool ι}
    (initial : LoanStable loan start.memory start.memory)
    (preserve : ∀ (pool : ThreadPool ι) (i : ι) (out : RunState),
      Sem.Step p cfg ext ((pool.threads i).resume pool.memory) out →
      LoanStable loan pool.memory (threadMemory out pool.memory))
    (run : Star (ThreadPool.Step p cfg ext) start finish) :
    LoanStable loan start.memory finish.memory := by
  induction run with
  | refl => exact initial
  | tail past tick ih =>
    cases tick with
    | run i out actual =>
      exact loan_stable_trans ih (preserve _ i out actual)

/-- Disjoint-write form of the scheduler invariant: each actual transition has
an explicit write set, the library frame theorem for that transition, and a
proof that this write set misses the reader's loan. -/
theorem ThreadPool.loan_frame_invariant {ι : Type} [DecidableEq ι]
    {p : Prog} {cfg : PointerConfig} {ext : ExtHandler} {loan : BlockSet}
    {start finish : ThreadPool ι}
    (initial : LoanStable loan start.memory start.memory)
    (frame : ∀ (pool : ThreadPool ι) (i : ι) (out : RunState),
      Sem.Step p cfg ext ((pool.threads i).resume pool.memory) out →
      ∃ writes : BlockSet,
        FramePreserved pool.memory (threadMemory out pool.memory) writes ∧
        ∀ b, loan b → ¬ writes b)
    (run : Star (ThreadPool.Step p cfg ext) start finish) :
    LoanStable loan start.memory finish.memory := by
  apply ThreadPool.loan_invariant initial (run := run)
  intro pool i out one
  obtain ⟨writes, hframe, hdisjoint⟩ := frame pool i out one
  exact frame_preserves_loan hframe hdisjoint

/-- Lift the getter's actual projected `dafsa` and counter-field reads across
arbitrarily many scheduled transitions.  This is the source-level frame
obligation for the dynamically loaded path: every transition, including the
reader's own, supplies a frame whose write set excludes the caller's context
block. -/
theorem ThreadPool.loaded_counter_reads_stable {ι : Type} [DecidableEq ι]
    {p : Prog} {cfg : PointerConfig} {ext : ExtHandler}
    {start finish : ThreadPool ι} {cb : BlockId} (countField : String)
    (loaded : Libpsl.Contract.loadedContextValid p.tags start.memory (.ptr cb 0))
    (frame : ∀ (pool : ThreadPool ι) (i : ι) (out : RunState),
      Sem.Step p cfg ext ((pool.threads i).resume pool.memory) out →
      ∃ writes : BlockSet,
        FramePreserved pool.memory (threadMemory out pool.memory) writes ∧
        ∀ b, b = cb → ¬ writes b)
    (run : Star (ThreadPool.Step p cfg ext) start finish) :
    Libpsl.Contract.field? p.tags start.memory (.ptr cb 0)
        Libpsl.Contract.ctxTy "dafsa" =
      Libpsl.Contract.field? p.tags finish.memory (.ptr cb 0)
        Libpsl.Contract.ctxTy "dafsa" ∧
    Libpsl.Contract.natField? p.tags start.memory (.ptr cb 0)
        Libpsl.Contract.ctxTy countField =
      Libpsl.Contract.natField? p.tags finish.memory (.ptr cb 0)
        Libpsl.Contract.ctxTy countField := by
  have stable := ThreadPool.loan_frame_invariant
    (loan := fun b => b = cb) (start := start) (finish := finish)
    (initial := fun _ _ _ => rfl)
    (frame := by
      intro pool i out one
      obtain ⟨writes, hframe, hdisjoint⟩ := frame pool i out one
      exact ⟨writes, hframe, hdisjoint⟩)
    run
  have hlive : start.memory.blocks cb ≠ none := by
    obtain ⟨ob, blk, hp, hblock, _, _, _⟩ := loaded.1
    have heq : cb = ob := by injection hp
    rw [heq, hblock]
    simp
  have hsame : start.memory.blocks cb = finish.memory.blocks cb :=
    (stable cb rfl hlive).symm
  have hreads := field_read_eq_of_block_eq p.tags
    (before := start.memory) (after := finish.memory) (b := cb)
    (off := 0) (ty := Libpsl.Contract.ctxTy) "dafsa" hsame
  have hcount := natField_read_eq_of_block_eq p.tags
    (before := start.memory) (after := finish.memory) (b := cb)
    (off := 0) (ty := Libpsl.Contract.ctxTy) countField hsame
  exact ⟨hreads, hcount⟩

import C99.Proof.Threads
import C99.Proof.InitNames
import C99.Spec
import Libpsl.Contract
import Libpsl.Code.src.«psl.c»
import Libpsl.SequentialSafety

/-! A source-level scheduler frame for readers.  A loan is a set of blocks the
reader may observe while suspended.  It can contain a heap context, static or
global input, and reader-private stack blocks.  Every scheduled transition must
frame the live loan; the theorem below lifts that condition through any finite
number of preemptions. -/

namespace Libpsl.Proof

open C99 Machine C99.Sem C99.Spec Libpsl.Psl Libpsl.Spec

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
def Cont.stackBlockIds : Cont → List BlockId
  | .stop _ => []
  | .stmts _ k => Cont.stackBlockIds k
  | .blockEnd _ blks k => blks ++ Cont.stackBlockIds k
  | .loop _ _ _ _ k => Cont.stackBlockIds k
  | .switchCont k => Cont.stackBlockIds k
  | .callFrame _ blks _ _ _ _ k => blks ++ Cont.stackBlockIds k

def ThreadControl.stackBlockIds : ThreadControl → List BlockId
  | .running _ _ blks _ k => blks ++ Cont.stackBlockIds k
  | .returned _ _ | .ub => []

def ReaderStackBlocks (thread : ThreadControl) : BlockSet :=
  fun b => match thread with
    | .running _ _ _ _ _ => b ∈ ThreadControl.stackBlockIds thread
    | .returned _ _ | .ub => False

def ThreadPool.PeerStep {ι : Type} [DecidableEq ι]
    (p : Prog) (cfg : PointerConfig) (ext : ExtHandler) (reader : ι)
    (before after : ThreadPool ι) : Prop :=
  ∃ pool peer out, before = pool ∧ peer ≠ reader ∧
    Sem.Step p cfg ext ((pool.threads peer).resume pool.memory) out ∧
    after = pool.afterStep peer out

theorem ThreadPool.peer_schedule_to_steps {ι : Type} [DecidableEq ι]
    {p : Prog} {cfg : PointerConfig} {ext : ExtHandler} {reader : ι}
    {start finish : ThreadPool ι}
    (run : Star (ThreadPool.PeerStep p cfg ext reader) start finish) :
    Star (ThreadPool.Step p cfg ext) start finish := by
  induction run with
  | refl => exact .refl _
  | tail past tick ih =>
    rcases tick with ⟨pool, peer, out, hbefore, _ , actual, hafter⟩
    rw [hbefore] at ih
    rw [hafter]
    exact .tail ih (.run pool peer out actual)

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

/-- A null pointer in a live reader-private parameter slot remains readable as
null across any finite peer schedule, provided each peer transition frames the
reader's actual stack blocks. This covers preemption after call setup and before
the first body load. -/
theorem ThreadPool.reader_stack_null_slot_stable {ι : Type} [DecidableEq ι]
    {p : Prog} {cfg : PointerConfig} {ext : ExtHandler} {reader : ι}
    {start finish : ThreadPool ι} {b : BlockId} {ty : CTy}
    (inStack : ReaderStackBlocks (start.threads reader) b)
    (hblock : start.memory.blocks b ≠ none)
    (nullRead : Sem.readVal p.tags start.memory b 0 ty = some .null)
    (frame : ∀ (pool : ThreadPool ι) (peer : ι) (out : RunState),
      peer ≠ reader →
      Sem.Step p cfg ext ((pool.threads peer).resume pool.memory) out →
      LoanStable (ReaderStackBlocks (pool.threads reader)) pool.memory
        (threadMemory out pool.memory))
    (run : Star (ThreadPool.PeerStep p cfg ext reader) start finish) :
    Sem.readVal p.tags finish.memory b 0 ty = some .null := by
  obtain ⟨_, stable⟩ := ThreadPool.reader_stack_stable_during_peers frame run
  have same : start.memory.blocks b = finish.memory.blocks b :=
    (stable b inStack hblock).symm
  calc
    Sem.readVal p.tags finish.memory b 0 ty =
        Sem.readVal p.tags start.memory b 0 ty :=
      (readVal_eq_of_block_eq p.tags 0 ty same).symm
    _ = some .null := nullRead

/-- The first actual Core variable read of a pointer parameter is determined by
the stable private slot contents. -/
theorem stepExprPure_null_ptr_var (prog : Prog) (cfg : PointerConfig)
    (env : Env) (m : Mem) (name : String) {b : BlockId} {ty el : CTy}
    (fs : List ExprFrame)
    (lookup : env.lookup name = some (b, ty))
    (ptrTy : ty.unqual = .ptr el) (decayTy : ty.decay = ty)
    (nullRead : Sem.readVal prog.tags m b 0 ty = some .null) :
    Sem.stepExprPure prog cfg env m [] (.eval .rval (.var name) fs) =
      some (.ret (.rval .null ty) fs, m, []) := by
  simp [Sem.stepExprPure, lookup, Sem.readPlace, ModSet.conflicts,
    ptrTy, decayTy, nullRead]

/-- Lift the actual pointer-parameter Core load across any finite peer-only
schedule after call setup. The peer frame is precisely the reader's stack loan. -/
theorem ThreadPool.reader_stack_null_var_load {ι : Type} [DecidableEq ι]
    {p : Prog} {cfg : PointerConfig} {ext : ExtHandler} {reader : ι}
    {start finish : ThreadPool ι} {b : BlockId} {env : Env}
    {name : String} {ty el : CTy} (fs : List ExprFrame)
    (inStack : ReaderStackBlocks (start.threads reader) b)
    (hblock : start.memory.blocks b ≠ none)
    (nullRead : Sem.readVal p.tags start.memory b 0 ty = some .null)
    (lookup : env.lookup name = some (b, ty))
    (ptrTy : ty.unqual = .ptr el) (decayTy : ty.decay = ty)
    (frame : ∀ (pool : ThreadPool ι) (peer : ι) (out : RunState),
      peer ≠ reader →
      Sem.Step p cfg ext ((pool.threads peer).resume pool.memory) out →
      LoanStable (ReaderStackBlocks (pool.threads reader)) pool.memory
        (threadMemory out pool.memory))
    (run : Star (ThreadPool.PeerStep p cfg ext reader) start finish) :
    Sem.stepExprPure p cfg env finish.memory [] (.eval .rval (.var name) fs) =
      some (.ret (.rval .null ty) fs, finish.memory, []) := by
  have hread := ThreadPool.reader_stack_null_slot_stable inStack hblock nullRead frame run
  exact stepExprPure_null_ptr_var p cfg env finish.memory name fs lookup ptrTy decayTy hread

/-- Convert the peer-stable Core load into the exact deterministic semantics
transition without unfolding unrelated statement or call cases. -/
theorem ThreadPool.reader_stack_null_var_stepDet {ι : Type} [DecidableEq ι]
    {p : Prog} {cfg : PointerConfig} {ext : ExtHandler} {reader : ι}
    {start finish : ThreadPool ι} {b : BlockId} {env : Env}
    {name : String} {ty el : CTy} (fs : List ExprFrame)
    {ctx : ExprCtx} {stack : List BlockId} {os : OSState} {k : Cont}
    (inStack : ReaderStackBlocks (start.threads reader) b)
    (hblock : start.memory.blocks b ≠ none)
    (nullRead : Sem.readVal p.tags start.memory b 0 ty = some .null)
    (lookup : env.lookup name = some (b, ty))
    (ptrTy : ty.unqual = .ptr el) (decayTy : ty.decay = ty)
    (frame : ∀ (pool : ThreadPool ι) (peer : ι) (out : RunState),
      peer ≠ reader →
      Sem.Step p cfg ext ((pool.threads peer).resume pool.memory) out →
      LoanStable (ReaderStackBlocks (pool.threads reader)) pool.memory
        (threadMemory out pool.memory))
    (run : Star (ThreadPool.PeerStep p cfg ext reader) start finish) :
    Sem.stepDet p cfg
      (.running (.expr (.eval .rval (.var name) fs) ctx []) env stack finish.memory os k) =
    some (.next (.running (.expr (.ret (.rval .null ty) fs) ctx [])
      env stack finish.memory os k)) := by
  have hcore := ThreadPool.reader_stack_null_var_load fs inStack hblock nullRead
    lookup ptrTy decayTy frame run
  have hdet : Sem.stepDet p cfg
      (.running (.expr (.eval .rval (.var name) fs) ctx []) env stack finish.memory os k) =
      (Sem.stepExprPure p cfg env finish.memory []
        (.eval .rval (.var name) fs)).map
          (fun (es', m', mods') => .next (.running (.expr es' ctx mods')
            env stack m' os k)) := rfl
  rw [hdet, hcore]
  rfl

theorem ThreadPool.reader_stack_null_var_sem_step {ι : Type} [DecidableEq ι]
    {p : Prog} {cfg : PointerConfig} {ext : ExtHandler} {reader : ι}
    {start finish : ThreadPool ι} {b : BlockId} {env : Env}
    {name : String} {ty el : CTy} (fs : List ExprFrame)
    {ctx : ExprCtx} {stack : List BlockId} {os : OSState} {k : Cont}
    (inStack : ReaderStackBlocks (start.threads reader) b)
    (hblock : start.memory.blocks b ≠ none)
    (nullRead : Sem.readVal p.tags start.memory b 0 ty = some .null)
    (lookup : env.lookup name = some (b, ty))
    (ptrTy : ty.unqual = .ptr el) (decayTy : ty.decay = ty)
    (frame : ∀ (pool : ThreadPool ι) (peer : ι) (out : RunState),
      peer ≠ reader →
      Sem.Step p cfg ext ((pool.threads peer).resume pool.memory) out →
      LoanStable (ReaderStackBlocks (pool.threads reader)) pool.memory
        (threadMemory out pool.memory))
    (run : Star (ThreadPool.PeerStep p cfg ext reader) start finish) :
    Sem.Step p cfg ext
      (.running (.expr (.eval .rval (.var name) fs) ctx []) env stack finish.memory os k)
      (.running (.expr (.ret (.rval .null ty) fs) ctx []) env stack finish.memory os k) := by
  exact .det (ThreadPool.reader_stack_null_var_stepDet fs inStack hblock nullRead
    lookup ptrTy decayTy frame run)

/-- Full scheduler path for the first null-parameter load: an arbitrary finite
peer-only prefix followed by the reader's actual `Sem.Step`. -/
theorem ThreadPool.reader_stack_null_var_schedule {ι : Type} [DecidableEq ι]
    {p : Prog} {cfg : PointerConfig} {ext : ExtHandler} {reader : ι}
    {start finish : ThreadPool ι} {b : BlockId} {env : Env}
    {name : String} {ty el : CTy} (fs : List ExprFrame)
    {ctx : ExprCtx} {stack : List BlockId} {os : OSState} {k : Cont}
    (readerAtLoad : start.threads reader =
      .running (.expr (.eval .rval (.var name) fs) ctx []) env stack os k)
    (inStack : ReaderStackBlocks (start.threads reader) b)
    (hblock : start.memory.blocks b ≠ none)
    (nullRead : Sem.readVal p.tags start.memory b 0 ty = some .null)
    (lookup : env.lookup name = some (b, ty))
    (ptrTy : ty.unqual = .ptr el) (decayTy : ty.decay = ty)
    (frame : ∀ (pool : ThreadPool ι) (peer : ι) (out : RunState),
      peer ≠ reader →
      Sem.Step p cfg ext ((pool.threads peer).resume pool.memory) out →
      LoanStable (ReaderStackBlocks (pool.threads reader)) pool.memory
        (threadMemory out pool.memory))
    (run : Star (ThreadPool.PeerStep p cfg ext reader) start finish) :
    Star (ThreadPool.Step p cfg ext) start
      (finish.afterStep reader
        (.running (.expr (.ret (.rval .null ty) fs) ctx []) env stack finish.memory os k)) := by
  have hsame := ThreadPool.reader_stack_stable_during_peers frame run
  have hsem := ThreadPool.reader_stack_null_var_sem_step
    (ctx := ctx) (stack := stack) (os := os) (k := k)
    fs inStack hblock nullRead lookup ptrTy decayTy frame run
  have hctrl : finish.threads reader =
      .running (.expr (.eval .rval (.var name) fs) ctx []) env stack os k :=
    hsame.1.trans readerAtLoad
  have hstep : Sem.Step p cfg ext
      ((finish.threads reader).resume finish.memory)
      (.running (.expr (.ret (.rval .null ty) fs) ctx []) env stack finish.memory os k) := by
    rw [hctrl]
    exact hsem
  have hprefix := ThreadPool.peer_schedule_to_steps run
  exact .tail hprefix (.run finish reader _ hstep)


/-- Writing a null pointer into a scalar parameter slot makes the real C read
of that slot return null. This connects `pushCallParams`'s initialization to
the first pointer load in a getter body. -/
theorem readVal_writeVal_null_ptr (tags : TypeEnv) {before after : Mem}
    {b : BlockId} {off : Int64} {blk : Block} {ty el : CTy}
    (hnc : ty.isConst = false) (hptr : ty.unqual = .ptr el)
    (hblock : before.blocks b = some blk)
    (write : Sem.writeVal before b off ty .null = some after) :
    Sem.readVal tags after b off ty = some .null := by
  have hwrite := write
  unfold Sem.writeVal at hwrite
  simp only [hnc, hblock, hptr, bind, Option.bind, Pure.pure, guard] at hwrite
  have halign : Mem.isAligned blk off 8 = true := by
    cases h : Mem.isAligned blk off 8 with
    | false => simp [h] at hwrite
    | true => rfl
  have hbytes : before.writeBytes b off Mem.encodeNull = some after := by
    simpa [halign] using hwrite
  have hread := C99.Proof.readBytes_writeBytes_same hblock hbytes
  have hblk' := C99.Proof.writeBytes_blocks_eq hblock hbytes
  have halign' : Mem.isAligned
      { blk with bytes := (fun i =>
        if off.toInt.toNat ≤ i ∧ i < off.toInt.toNat + Mem.encodeNull.length then
          Mem.encodeNull[i - off.toInt.toNat]?.getD .undef else blk.bytes i) }
      off 8 = true := by simpa [Mem.isAligned] using halign
  have hread8 : after.readBytes b off 8 = some Mem.encodeNull := by simpa using hread
  unfold Sem.readVal
  simp only [hptr]
  rw [hblk']
  have halign'' : Mem.isAligned
      { blk with bytes := (fun i =>
        if off.toInt.toNat ≤ i ∧ i < off.toInt.toNat + Mem.encodeNull.length then
          Mem.encodeNull[i - off.toInt.toNat]?.getD .undef else blk.bytes i) }
      off 8 = true := by simpa [Mem.isAligned] using halign
  simp only [halign'', C99.Proof.guard_true, bind, Option.bind]
  rw [hread8]
  simp

theorem readVal_null_ptr_implies_live {tags : TypeEnv} {m : Mem}
    {b : BlockId} {ty el : CTy}
    (ptrTy : ty.unqual = .ptr el)
    (read : Sem.readVal tags m b 0 ty = some .null) :
    m.blocks b ≠ none := by
  unfold Sem.readVal at read
  simp only [ptrTy] at read
  cases hblock : m.blocks b with
  | none => simp [hblock] at read
  | some blk => simp

/-- Successful setup of a single null pointer argument allocates the parameter
slot in the *current* memory and initializes that real slot to null. The block
ID is intentionally existential: peers may have changed `nextBlock` before the
call transition. -/
theorem pushCallParams_single_null (tags : TypeEnv) {m : Mem}
    {base : Nat → UInt64} {p : Param} {env : Env} {blks : List BlockId}
    {env' : Env} {blks' : List BlockId} {m' : Mem}
    {el : CTy}
    (ptrTy : p.ty.unqual = .ptr el)
    (hpush : pushCallParams tags m base 0 [(p, .null)] env blks =
      some (env', blks', m')) :
    ∃ b, env' = (p.name, b, p.ty) :: env ∧
      blks' = b :: blks ∧
      Sem.readVal tags m' b 0 p.ty.stripConst = some .null := by
  simp only [pushCallParams] at hpush
  split at hpush
  · split at hpush
    · split at hpush
      ·
        rename_i hsz hal hba
        cases halloc : m.alloc (max 1 (sizeofTy tags p.ty))
            (max 1 (alignofTy tags p.ty)) .rw .stack (base 0) (fun _ => .undef)
            (by assumption) (by assumption) (by assumption) with
        | mk b m1 =>
          simp only [halloc] at hpush
          cases hwrite : writeVal m1 b 0 p.ty.stripConst .null with
          | none => simp [hwrite] at hpush
          | some m2 =>
            simp only [hwrite] at hpush
            cases hpush
            refine ⟨b, rfl, rfl, ?_⟩
            apply readVal_writeVal_null_ptr tags
            · simp
            · simpa [CTy.stripConst] using ptrTy
            · have hb : b = m.nextBlock := by
                simpa [Mem.alloc] using (congrArg Prod.fst halloc).symm
              have hsnd : (m.alloc (max 1 (sizeofTy tags p.ty))
                  (max 1 (alignofTy tags p.ty)) .rw .stack (base 0)
                  (fun _ => .undef) hsz hal hba).2 = m1 := by
                simpa using congrArg Prod.snd halloc
              have hblock : m1.blocks b = some
                  ⟨max 1 (sizeofTy tags p.ty), max 1 (alignofTy tags p.ty),
                    .rw, .stack, base 0, fun _ => .undef,
                    hsz, hal, hba⟩ := by
                rw [hb, ← hsnd]
                exact C99.Proof.alloc_blocks_eq m _ _ .rw .stack _ _ hsz hal hba
              exact hblock
            · exact hwrite
      · simp at hpush
    · simp at hpush
  · simp at hpush

/-- Parameter allocation always consumes the current fresh block identifier,
even when the caller supplies a nonzero aligned base address. -/
theorem pushCallParams_single_null_nextBlock (tags : TypeEnv) {m : Mem}
    {base : Nat → UInt64} {p : Param} {env : Env} {blks : List BlockId}
    {env' : Env} {blks' : List BlockId} {m' : Mem} {el : CTy}
    (ptrTy : p.ty.unqual = .ptr el)
    (hpush : pushCallParams tags m base 0 [(p, .null)] env blks =
      some (env', blks', m')) :
    ∃ b, b = m.nextBlock ∧ env' = (p.name, b, p.ty) :: env ∧
      blks' = b :: blks ∧ Sem.readVal tags m' b 0 p.ty.stripConst = some .null := by
  obtain ⟨b, henv, hblks, hread⟩ := pushCallParams_single_null tags ptrTy hpush
  obtain ⟨hsz, hal, hba, m2, hwrite, hrest⟩ := C99.Proof.pushCallParams_cons_inv hpush
  simp only [C99.Proof.pushCallParams_zero, Option.some.injEq, Prod.mk.injEq] at hrest
  rcases hrest with ⟨henv', hblks', hm'⟩
  have hids : b :: blks = m.nextBlock :: blks := by
    rw [← hblks, hblks']
  have hb : b = m.nextBlock := by
    injection hids with hb
  exact ⟨b, hb, henv, hblks, hread⟩

/-- The real parameter-spill routine can write only its fresh stack block. Any
block already present below `nextBlock` is unchanged, independent of parameter
count, chosen aligned bases, or their values. -/
theorem pushCallParams_preserves_old_block {tags : TypeEnv} {m m' : Mem}
    {base : Nat → UInt64} {idx : Nat} {pvs : List (Param × Val)}
    {env env' : Env} {blks blks' : List BlockId} {b : BlockId}
    (frame : C99.Proof.LocalFrameMem m m blks)
    (hpush : pushCallParams tags m base idx pvs env blks = some (env', blks', m'))
    (old : b < m.nextBlock) : m'.blocks b = m.blocks b := by
  have hframe : C99.Proof.LocalFrameMem m m' blks' :=
    C99.Proof.pushCallParams_localFrameMem frame hpush
  exact hframe.2.1 b old

/-- The successful call setup above also justifies the first real Core load of
the caller's null argument after the function body starts. -/
theorem pushCallParams_single_null_load_eval (prog : Prog) (cfg : PointerConfig)
    {m : Mem} {base : Nat → UInt64} {p : Param} {env : Env}
    {env' : Env} {blks' : List BlockId} {m' : Mem} {el : CTy}
    (ptrTy : p.ty.unqual = .ptr el)
    (stripEq : p.ty.stripConst = p.ty)
    (decayEq : p.ty.decay = p.ty)
    (hpush : pushCallParams prog.tags m base 0 [(p, .null)] env [] =
      some (env', blks', m')) :
    ∃ b, env' = (p.name, b, p.ty) :: env ∧
      Sem.stepExprPure prog cfg env' m' []
        (.eval .rval (.var p.name) []) =
      some (.ret (.rval .null p.ty) [], m', []) := by
  obtain ⟨b, henv, _, hread⟩ := pushCallParams_single_null prog.tags ptrTy hpush
  have hreadTy : Sem.readVal prog.tags m' b 0 p.ty = some .null := by
    simpa [stripEq] using hread
  refine ⟨b, henv, ?_⟩
  simp [Sem.stepExprPure, henv, Sem.readPlace,
    ModSet.conflicts, ptrTy, decayEq, hreadTy]

/-- End-to-end call-setup slice: a successful `pushCallParams` for the actual
null argument, followed by any finite peer-only schedule, then the reader's
first C semantics step loading that parameter. The parameter block is selected
from the call-time memory and becomes part of the reader's private stack loan. -/
theorem ThreadPool.pushCallParams_null_var_schedule {ι : Type} [DecidableEq ι]
    {p : Prog} {cfg : PointerConfig} {ext : ExtHandler} {reader : ι}
    {start finish : ThreadPool ι} {m : Mem} {base : Nat → UInt64}
    {arg : Param} {staticEnv : Env} {env' : Env} {blks' : List BlockId}
    {m' : Mem} {el : CTy} {fs : List ExprFrame}
    {ctx : ExprCtx} {os : OSState} {k : Cont}
    (ptrTy : arg.ty.unqual = .ptr el)
    (stripEq : arg.ty.stripConst = arg.ty)
    (decayEq : arg.ty.decay = arg.ty)
    (hpush : pushCallParams p.tags m base 0 [(arg, .null)] staticEnv [] =
      some (env', blks', m'))
    (memory : start.memory = m')
    (readerAtLoad : start.threads reader =
      .running (.expr (.eval .rval (.var arg.name) fs) ctx []) env' blks' os k)
    (frame : ∀ (pool : ThreadPool ι) (peer : ι) (out : RunState),
      peer ≠ reader →
      Sem.Step p cfg ext ((pool.threads peer).resume pool.memory) out →
      LoanStable (ReaderStackBlocks (pool.threads reader)) pool.memory
        (threadMemory out pool.memory))
    (run : Star (ThreadPool.PeerStep p cfg ext reader) start finish) :
    Star (ThreadPool.Step p cfg ext) start
      (finish.afterStep reader
        (.running (.expr (.ret (.rval .null arg.ty) fs) ctx []) env' blks' finish.memory os k)) := by
  obtain ⟨b, henv, hblks, hread⟩ := pushCallParams_single_null p.tags ptrTy hpush
  have hreadTy : Sem.readVal p.tags m' b 0 arg.ty = some .null := by
    simpa [stripEq] using hread
  have hblock : start.memory.blocks b ≠ none := by
    rw [memory]
    exact readVal_null_ptr_implies_live ptrTy hreadTy
  have hreadStart : Sem.readVal p.tags start.memory b 0 arg.ty = some .null := by
    rw [memory]
    exact hreadTy
  have hlookup : env'.lookup arg.name = some (b, arg.ty) := by
    rw [henv]
    simp [List.lookup]
  have hstack : ReaderStackBlocks (start.threads reader) b := by
    simp [ReaderStackBlocks, ThreadControl.stackBlockIds, readerAtLoad, hblks]
  exact ThreadPool.reader_stack_null_var_schedule fs readerAtLoad hstack hblock
    hreadStart hlookup ptrTy decayEq frame run

theorem readPlace_ptr_eq_of_block_eq (tags : TypeEnv) {before after : Mem}
    {b : BlockId} (mods : ModSet) (off : Int64) (ty : CTy) {el : CTy}
    (ptrTy : ty.unqual = .ptr el)
    (same : before.blocks b = after.blocks b) :
    Sem.readPlace tags before mods .rval b off ty =
      Sem.readPlace tags after mods .rval b off ty := by
  unfold Sem.readPlace
  simp only [ptrTy]
  rw [readVal_eq_of_block_eq tags off ty same]

theorem readPlace_int_eq_of_block_eq (tags : TypeEnv) {before after : Mem}
    {b : BlockId} (mods : ModSet) (off : Int64) (ty : CTy) {ik : IntKind}
    (intTy : ty.unqual = .int ik)
    (same : before.blocks b = after.blocks b) :
    Sem.readPlace tags before mods .rval b off ty =
      Sem.readPlace tags after mods .rval b off ty := by
  unfold Sem.readPlace
  simp only [intTy]
  rw [readVal_eq_of_block_eq tags off ty same]

/-- Ignore the memory component when comparing one pure Core evaluation step. -/
def CoreEvalShape (step : Option (ExprState × Mem × ModSet)) :
    Option (ExprState × ModSet) :=
  step.map fun (es, _, mods) => (es, mods)

/-- One actual `p->field` Core evaluation step has the same expression result
when the projected field read agrees. The output memories may differ elsewhere;
the theorem preserves each side's own memory component. -/
theorem stepExprPure_arrow_shape_eq (prog : Prog) (cfg : PointerConfig)
    (env : Env) {before after : Mem} (mods : ModSet) {b : BlockId}
    (off : Int64) (structTy : CTy) (field : String) (fs : List C99.Sem.ExprFrame)
    {foff : Nat} {fieldTy : CTy}
    (layout : fieldLayout? prog.tags structTy field = some (foff, fieldTy))
    (readEq : Sem.readPlace prog.tags before mods .rval b
        (off + Int64.ofInt foff) fieldTy =
      Sem.readPlace prog.tags after mods .rval b
        (off + Int64.ofInt foff) fieldTy) :
    CoreEvalShape (Sem.stepExprPure prog cfg env before mods
        (.ret (.rval (.ptr b off) (.ptr structTy)) (.arrowF .rval field :: fs))) =
      CoreEvalShape (Sem.stepExprPure prog cfg env after mods
        (.ret (.rval (.ptr b off) (.ptr structTy)) (.arrowF .rval field :: fs))) := by
  simp only [Sem.stepExprPure, layout, CTy.unqual]
  cases hread : Sem.readPlace prog.tags after mods .rval b
      (off + Int64.ofInt foff) fieldTy <;>
    simp [CoreEvalShape, readEq, hread]

theorem stepExprPure_arrow_ptr_shape_eq_of_block_eq (prog : Prog) (cfg : PointerConfig)
    (env : Env) {before after : Mem} (mods : ModSet) {b : BlockId}
    (off : Int64) (structTy : CTy) (field : String) (fs : List C99.Sem.ExprFrame)
    {foff : Nat} {fieldTy el : CTy}
    (layout : fieldLayout? prog.tags structTy field = some (foff, fieldTy))
    (ptrTy : fieldTy.unqual = .ptr el)
    (same : before.blocks b = after.blocks b) :
    CoreEvalShape (Sem.stepExprPure prog cfg env before mods
        (.ret (.rval (.ptr b off) (.ptr structTy)) (.arrowF .rval field :: fs))) =
      CoreEvalShape (Sem.stepExprPure prog cfg env after mods
        (.ret (.rval (.ptr b off) (.ptr structTy)) (.arrowF .rval field :: fs))) := by
  apply stepExprPure_arrow_shape_eq prog cfg env mods off structTy field fs layout
  exact readPlace_ptr_eq_of_block_eq prog.tags mods
    (off + Int64.ofInt foff) fieldTy ptrTy same

theorem stepExprPure_arrow_int_shape_eq_of_block_eq (prog : Prog) (cfg : PointerConfig)
    (env : Env) {before after : Mem} (mods : ModSet) {b : BlockId}
    (off : Int64) (structTy : CTy) (field : String) (fs : List C99.Sem.ExprFrame)
    {foff : Nat} {fieldTy : CTy} {ik : IntKind}
    (layout : fieldLayout? prog.tags structTy field = some (foff, fieldTy))
    (intTy : fieldTy.unqual = .int ik)
    (same : before.blocks b = after.blocks b) :
    CoreEvalShape (Sem.stepExprPure prog cfg env before mods
        (.ret (.rval (.ptr b off) (.ptr structTy)) (.arrowF .rval field :: fs))) =
      CoreEvalShape (Sem.stepExprPure prog cfg env after mods
        (.ret (.rval (.ptr b off) (.ptr structTy)) (.arrowF .rval field :: fs))) := by
  apply stepExprPure_arrow_shape_eq prog cfg env mods off structTy field fs layout
  exact readPlace_int_eq_of_block_eq prog.tags mods
    (off + Int64.ofInt foff) fieldTy intTy same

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

/-- Require a live block loan only while the reader can still dereference it.
The final return may pop a private stack block; the returned thread has no more
reads, so its private-stack loan is discharged. -/
def LiveLoanStable (loan : BlockSet) (base : Mem) : ThreadControl → Mem → Prop
  | .running _ _ _ _ _, current => LoanStable loan base current
  | .returned _ _, _ | .ub, _ => True

/-- A memory-dependent finite reader path.  Each C step may inspect the loaned
blocks and may update memory, but while the next state is still running it must
preserve the loan.  A returned control state may have popped its private stack. -/
inductive LoanReturn (p : Prog) (cfg : PointerConfig) (ext : ExtHandler)
    (v : Val) (base : Mem) (loan : BlockSet) : ThreadControl → Prop where
  | done (os : OSState) : LoanReturn p cfg ext v base loan (.returned v os)
  | tick {ctrl : Control} {env : Env} {stack : List BlockId} {os : OSState}
      {k : Cont} {next : ThreadControl}
      (enabled : ∀ current, LoanStable loan base current →
        ∃ out, Sem.Step p cfg ext (.running ctrl env stack current os k) out ∧
          ThreadControl.suspend out = next)
      (only : ∀ current out, LoanStable loan base current →
        Sem.Step p cfg ext (.running ctrl env stack current os k) out →
        ThreadControl.suspend out = next)
      (preserve : ∀ current out, LoanStable loan base current →
        Sem.Step p cfg ext (.running ctrl env stack current os k) out →
        LiveLoanStable loan base next (threadMemory out current))
      (rest : LoanReturn p cfg ext v base loan next) :
      LoanReturn p cfg ext v base loan (.running ctrl env stack os k)

/-- Generalized finite source path for a reader invocation with an explicit
terminal thread control. Intermediate steps retain the live loan. The `exit`
constructor is the only rule that discharges it: the final C step must land in
the specified caller continuation, which may have freed a callee-private stack
slot and may itself still be running. -/
inductive LoanControlPath (p : Prog) (cfg : PointerConfig) (ext : ExtHandler)
    (base : Mem) (loan : BlockSet) (target : ThreadControl) : ThreadControl → Prop where
  | done : LoanControlPath p cfg ext base loan target target
  | tick {ctrl : Control} {env : Env} {stack : List BlockId} {os : OSState}
      {k : Cont} {next : ThreadControl}
      (enabled : ∀ current, LoanStable loan base current →
        ∃ out, Sem.Step p cfg ext (.running ctrl env stack current os k) out ∧
          ThreadControl.suspend out = next)
      (only : ∀ current out, LoanStable loan base current →
        Sem.Step p cfg ext (.running ctrl env stack current os k) out →
        ThreadControl.suspend out = next)
      (preserve : ∀ current out, LoanStable loan base current →
        Sem.Step p cfg ext (.running ctrl env stack current os k) out →
        LiveLoanStable loan base next (threadMemory out current))
      (rest : LoanControlPath p cfg ext base loan target next) :
      LoanControlPath p cfg ext base loan target (.running ctrl env stack os k)
  | exit {ctrl : Control} {env : Env} {stack : List BlockId} {os : OSState}
      {k : Cont}
      (enabled : ∀ current, LoanStable loan base current →
        ∃ out, Sem.Step p cfg ext (.running ctrl env stack current os k) out ∧
          ThreadControl.suspend out = target)
      (only : ∀ current out, LoanStable loan base current →
        Sem.Step p cfg ext (.running ctrl env stack current os k) out →
        ThreadControl.suspend out = target) :
      LoanControlPath p cfg ext base loan target (.running ctrl env stack os k)

private theorem stepDet_unique_next {p : Prog} {cfg : PointerConfig} {ext : ExtHandler}
    {s t u : RunState}
    (det : Sem.stepDet p cfg s = some (.next t))
    (one : Sem.Step p cfg ext s u) : u = t := by
  cases one with
  | det h => rw [det] at h; cases h; rfl
  | det_ub h | readUndefInt h | strLit h | localDecl h | localDecl_ub h
  | call_internal h | call_internal_ub h | call_ext h | call_ext_ub h =>
    rw [det] at h
    cases h

theorem LoanReturn.det_running {p : Prog} {cfg : PointerConfig} {ext : ExtHandler}
    {v : Val} {base : Mem} {loan : BlockSet}
    {ctrl : Control} {env : Env} {stack : List BlockId} {os : OSState} {k : Cont}
    {nextCtrl : Control} {nextEnv : Env} {nextStack : List BlockId}
    {nextOS : OSState} {nextK : Cont}
    (det : ∀ current, LoanStable loan base current →
      Sem.stepDet p cfg (.running ctrl env stack current os k) =
        some (.next (.running nextCtrl nextEnv nextStack current nextOS nextK)))
    (rest : LoanReturn p cfg ext v base loan
      (.running nextCtrl nextEnv nextStack nextOS nextK)) :
    LoanReturn p cfg ext v base loan (.running ctrl env stack os k) := by
  refine .tick (next := .running nextCtrl nextEnv nextStack nextOS nextK) ?_ ?_ ?_ rest
  · intro current hstable
    exact ⟨_, .det (det current hstable), rfl⟩
  · intro current out hstable one
    exact congrArg ThreadControl.suspend (stepDet_unique_next (det current hstable) one)
  · intro current out hstable one
    rw [stepDet_unique_next (det current hstable) one]
    exact hstable

theorem LoanReturn.det_return {p : Prog} {cfg : PointerConfig} {ext : ExtHandler}
    {v : Val} {base : Mem} {loan : BlockSet}
    {ctrl : Control} {env : Env} {stack : List BlockId} {os : OSState} {k : Cont}
    {ret : Val} {retOS : OSState}
    (det : ∀ current, LoanStable loan base current →
      ∃ returnedMem,
        Sem.stepDet p cfg (.running ctrl env stack current os k) =
          some (.next (.returned ret returnedMem retOS)))
    (rest : ret = v) :
    LoanReturn p cfg ext v base loan (.running ctrl env stack os k) := by
  subst ret
  refine .tick (next := .returned v retOS) ?_ ?_ ?_ (.done retOS)
  · intro current hstable
    obtain ⟨returnedMem, hdet⟩ := det current hstable
    exact ⟨_, .det hdet, rfl⟩
  · intro current out hstable one
    obtain ⟨returnedMem, hdet⟩ := det current hstable
    rw [stepDet_unique_next hdet one]
    rfl
  · intro current out hstable one
    trivial

theorem LoanControlPath.det_tick {p : Prog} {cfg : PointerConfig} {ext : ExtHandler}
    {base : Mem} {loan : BlockSet} {target : ThreadControl}
    {ctrl : Control} {env : Env} {stack : List BlockId} {os : OSState} {k : Cont}
    {nextCtrl : Control} {nextEnv : Env} {nextStack : List BlockId}
    {nextOS : OSState} {nextK : Cont}
    (det : ∀ current, LoanStable loan base current →
      Sem.stepDet p cfg (.running ctrl env stack current os k) =
        some (.next (.running nextCtrl nextEnv nextStack current nextOS nextK)))
    (rest : LoanControlPath p cfg ext base loan target
      (.running nextCtrl nextEnv nextStack nextOS nextK)) :
    LoanControlPath p cfg ext base loan target (.running ctrl env stack os k) := by
  refine .tick (next := .running nextCtrl nextEnv nextStack nextOS nextK) ?_ ?_ ?_ rest
  · intro current hstable
    exact ⟨_, .det (det current hstable), rfl⟩
  · intro current out hstable one
    exact congrArg ThreadControl.suspend (stepDet_unique_next (det current hstable) one)
  · intro current out hstable one
    rw [stepDet_unique_next (det current hstable) one]
    exact hstable

theorem LoanControlPath.det_exit {p : Prog} {cfg : PointerConfig} {ext : ExtHandler}
    {base : Mem} {loan : BlockSet} {target : ThreadControl}
    {ctrl : Control} {env : Env} {stack : List BlockId} {os : OSState} {k : Cont}
    (det : ∀ current, LoanStable loan base current →
      ∃ next, Sem.stepDet p cfg (.running ctrl env stack current os k) =
        some (.next next) ∧ ThreadControl.suspend next = target) :
    LoanControlPath p cfg ext base loan target (.running ctrl env stack os k) := by
  refine .exit ?_ ?_
  · intro current hstable
    obtain ⟨next, hdet, htarget⟩ := det current hstable
    exact ⟨_, .det hdet, htarget⟩
  · intro current out hstable one
    obtain ⟨next, hdet, htarget⟩ := det current hstable
    rw [stepDet_unique_next hdet one]
    exact htarget

private theorem star_append {α : Type} {R : α → α → Prop} {a b c : α}
    (first : Star R a b) (second : Star R b c) : Star R a c := by
  induction second with
  | refl => exact first
  | tail _ step ih => exact .tail ih step

private theorem ThreadPool.peer_prefix_reader_unchanged {ι : Type} [DecidableEq ι]
    {p : Prog} {cfg : PointerConfig} {ext : ExtHandler} {reader : ι}
    {start finish : ThreadPool ι}
    (run : Star (ThreadPool.PeerStep p cfg ext reader) start finish) :
    finish.threads reader = start.threads reader := by
  induction run with
  | refl => rfl
  | tail past tick ih =>
    rcases tick with ⟨pool, peer, out, hbefore, hpeer, actual, hafter⟩
    rw [hbefore] at ih
    rw [hafter]
    simpa [ThreadPool.afterStep, hpeer.symm] using ih

private theorem ThreadPool.loan_stable_peer_prefix {ι : Type} [DecidableEq ι]
    {p : Prog} {cfg : PointerConfig} {ext : ExtHandler} {reader : ι}
    {loan : BlockSet} {start finish : ThreadPool ι}
    (peerFrame : ∀ (pool : ThreadPool ι) (peer : ι) (out : RunState),
      peer ≠ reader →
      Sem.Step p cfg ext ((pool.threads peer).resume pool.memory) out →
      LoanStable loan pool.memory (threadMemory out pool.memory))
    (run : Star (ThreadPool.PeerStep p cfg ext reader) start finish) :
    LoanStable loan start.memory finish.memory := by
  induction run with
  | refl => exact fun _ _ _ => rfl
  | tail past tick ih =>
    rcases tick with ⟨pool, peer, out, hbefore, hpeer, actual, hafter⟩
    rw [hbefore] at ih
    have frame := peerFrame pool peer out hpeer actual
    rw [hafter]
    exact loan_stable_trans ih frame

/-- Execute a `LoanControlPath` in the shared-memory thread pool. This runs the
reader's path steps consecutively; the separate peer-prefix theorem below lets
an arbitrary finite cohort run before the reader joins and returns. -/
theorem LoanControlPath.run_in_pool {ι : Type} [DecidableEq ι]
    {p : Prog} {cfg : PointerConfig} {ext : ExtHandler}
    {base : Mem} {loan : BlockSet} {target : ThreadControl} {reader : ι}
    {thread : ThreadControl} {pool : ThreadPool ι}
    (path : LoanControlPath p cfg ext base loan target thread)
    (control : pool.threads reader = thread)
    (live : LiveLoanStable loan base thread pool.memory) :
    ∃ finish, Star (ThreadPool.Step p cfg ext) pool finish ∧
      finish.threads reader = target := by
  induction path generalizing pool with
  | done => exact ⟨pool, .refl _, control⟩
  | @tick ctrl env stack os k next enabled only preserve rest ih =>
    have stable : LoanStable loan base pool.memory := by
      simpa [LiveLoanStable, control] using live
    obtain ⟨out, one, nextCtrl⟩ := enabled pool.memory stable
    have actual : Sem.Step p cfg ext
        ((pool.threads reader).resume pool.memory) out := by
      simpa [control, ThreadControl.resume] using one
    let after := pool.afterStep reader out
    have afterControl : after.threads reader = next := by
      simp [after, ThreadPool.afterStep, nextCtrl]
    have afterLive : LiveLoanStable loan base next after.memory := by
      simpa [after, ThreadPool.afterStep, nextCtrl] using preserve pool.memory out stable one
    obtain ⟨finish, suffix, finished⟩ := ih (pool := after) afterControl afterLive
    exact ⟨finish, star_append (.tail (.refl pool) (.run pool reader out actual)) suffix,
      finished⟩
  | @exit ctrl env stack os k enabled only =>
    have stable : LoanStable loan base pool.memory := by
      simpa [LiveLoanStable, control] using live
    obtain ⟨out, one, targetCtrl⟩ := enabled pool.memory stable
    have actual : Sem.Step p cfg ext
        ((pool.threads reader).resume pool.memory) out := by
      simpa [control, ThreadControl.resume] using one
    let after := pool.afterStep reader out
    have afterControl : after.threads reader = target := by
      simp [after, ThreadPool.afterStep, targetCtrl]
    exact ⟨after, .tail (.refl pool) (.run pool reader out actual), afterControl⟩

/-- An arbitrary finite peer-only prefix may precede a reader's entire
loan-framed path. Peers must preserve the explicit source loan at each step;
the result is a real `ThreadPool.Step` schedule ending exactly when the reader
reaches its target continuation. -/
theorem ThreadPool.peer_prefix_then_loan_control_path {ι : Type} [DecidableEq ι]
    {p : Prog} {cfg : PointerConfig} {ext : ExtHandler} {reader : ι}
    {base : Mem} {loan : BlockSet} {target : ThreadControl}
    {start peers : ThreadPool ι}
    (path : LoanControlPath p cfg ext base loan target (start.threads reader))
    (live : LiveLoanStable loan base (start.threads reader) start.memory)
    (peerFrame : ∀ (pool : ThreadPool ι) (peer : ι) (out : RunState),
      peer ≠ reader →
      Sem.Step p cfg ext ((pool.threads peer).resume pool.memory) out →
      LoanStable loan pool.memory (threadMemory out pool.memory))
    (peerRun : Star (ThreadPool.PeerStep p cfg ext reader) start peers) :
    ∃ finish, Star (ThreadPool.Step p cfg ext) start finish ∧
      finish.threads reader = target := by
  have hthread := ThreadPool.peer_prefix_reader_unchanged peerRun
  have hlive : LiveLoanStable loan base (peers.threads reader) peers.memory := by
    cases hctrl : start.threads reader with
    | running ctrl env stack os k =>
      have initial : LoanStable loan base start.memory := by
        simpa [LiveLoanStable, hctrl] using live
      have peerStable := ThreadPool.loan_stable_peer_prefix peerFrame peerRun
      have stable := loan_stable_trans initial peerStable
      simpa [LiveLoanStable, hthread, hctrl] using stable
    | returned v os | ub =>
      simp [LiveLoanStable, hthread, hctrl]
  have hprefix := ThreadPool.peer_schedule_to_steps peerRun
  obtain ⟨last, bodyRun, htarget⟩ :=
    LoanControlPath.run_in_pool path hthread (by simpa [hthread] using hlive)
  exact ⟨last, star_append hprefix bodyRun, htarget⟩

private theorem LoanReturn.advance {p : Prog} {cfg : PointerConfig} {ext : ExtHandler}
    {v : Val} {base : Mem} {loan : BlockSet} {thread : ThreadControl} {current : Mem}
    (path : LoanReturn p cfg ext v base loan thread)
    (live : LiveLoanStable loan base thread current) {out : RunState}
    (one : Sem.Step p cfg ext (thread.resume current) out) :
    ∃ next, LoanReturn p cfg ext v base loan next ∧
      ThreadControl.suspend out = next ∧
      LiveLoanStable loan base next (threadMemory out current) := by
  cases path with
  | done => exact False.elim (C99.Proof.step_not_returned one)
  | @tick ctrl env stack os k next enabled only keep rest =>
    have hsource : LoanStable loan base current := live
    exact ⟨next, rest, only current out hsource one, keep current out hsource one⟩

private theorem LiveLoanStable.peer_step {loan : BlockSet} {base before after : Mem}
    {thread : ThreadControl}
    (live : LiveLoanStable loan base thread before)
    (frame : LoanStable loan before after) :
    LiveLoanStable loan base thread after := by
  cases thread with
  | running ctrl env stack os k =>
    change LoanStable loan base before at live
    intro b hloan halive
    have hbase := live b hloan halive
    exact (frame b hloan (by rw [hbase]; exact halive)).trans hbase
  | returned v os | ub => trivial

/-- During a scheduled invocation, the reader is either still on a residual
source path with its live loan, or it has reached the caller continuation. The
loan is intentionally discharged at the join: the callee's private stack
slot may have been freed by the return step. -/
def LoanPathInvariant {ι : Type} (p : Prog) (cfg : PointerConfig) (ext : ExtHandler)
    (base : Mem) (loan : BlockSet) (target : ThreadControl) (reader : ι)
    (pool : ThreadPool ι) : Prop :=
  pool.threads reader = target ∨
    ∃ _path : LoanControlPath p cfg ext base loan target (pool.threads reader),
      LiveLoanStable loan base (pool.threads reader) pool.memory

/-- One arbitrary pool step preserves the residual getter path. A reader step
is permitted only before the join; this is the exact scope needed to claim
safety through return without imposing any contract on the caller after it
resumes. -/
theorem ThreadPool.loan_path_step {ι : Type} [DecidableEq ι]
    {p : Prog} {cfg : PointerConfig} {ext : ExtHandler}
    {base : Mem} {loan : BlockSet} {target : ThreadControl} {reader i : ι}
    {pool : ThreadPool ι} {out : RunState}
    (frame : ∀ (pool : ThreadPool ι) (peer : ι) (out : RunState),
      peer ≠ reader →
      Sem.Step p cfg ext ((pool.threads peer).resume pool.memory) out →
      LoanStable loan pool.memory (threadMemory out pool.memory))
    (inv : LoanPathInvariant p cfg ext base loan target reader pool)
    (one : Sem.Step p cfg ext ((pool.threads i).resume pool.memory) out)
    (beforeJoin : pool.threads reader = target → i ≠ reader) :
    LoanPathInvariant p cfg ext base loan target reader (pool.afterStep i out) := by
  by_cases sel : i = reader
  case pos =>
    subst i
    rcases inv with joined | ⟨path, live⟩
    · exact False.elim (beforeJoin joined rfl)
    · cases hcontrol : pool.threads reader with
      | running ctrl env stack os k =>
        rw [hcontrol] at path
        rw [hcontrol] at one
        cases path with
        | done => exact False.elim (beforeJoin hcontrol rfl)
        | @tick ctrl env stack os k next enabled only preserve rest =>
          have hstable : LoanStable loan base pool.memory := by
            simpa [LiveLoanStable, hcontrol] using live
          have nextEq : ThreadControl.suspend out = next := by
            apply only pool.memory out hstable
            simpa [ThreadControl.resume] using one
          have nextLive : LiveLoanStable loan base next (threadMemory out pool.memory) :=
            preserve pool.memory out hstable (by simpa [ThreadControl.resume] using one)
          have afterControl : (pool.afterStep reader out).threads reader = next := by
            simp [ThreadPool.afterStep, nextEq]
          have afterPath : LoanControlPath p cfg ext base loan target
              ((pool.afterStep reader out).threads reader) := by
            rw [afterControl]
            exact rest
          have afterLive : LiveLoanStable loan base
              ((pool.afterStep reader out).threads reader) (pool.afterStep reader out).memory := by
            rw [afterControl]
            change LiveLoanStable loan base next (threadMemory out pool.memory)
            exact nextLive
          exact Or.inr ⟨afterPath, afterLive⟩
        | @exit ctrl env stack os k enabled only =>
          have hstable : LoanStable loan base pool.memory := by
            simpa [LiveLoanStable, hcontrol] using live
          have targetEq : ThreadControl.suspend out = target := by
            apply only pool.memory out hstable
            simpa [ThreadControl.resume] using one
          exact Or.inl (by simp [ThreadPool.afterStep, targetEq])
      | returned v ros =>
        rw [hcontrol] at path
        cases path with
        | done => exact False.elim (beforeJoin hcontrol rfl)
      | ub =>
        rw [hcontrol] at path
        cases path with
        | done => exact False.elim (beforeJoin hcontrol rfl)
  case neg sel =>
    have sel' : reader ≠ i := Ne.symm sel
    have hreader : (pool.afterStep i out).threads reader = pool.threads reader := by
      simp [ThreadPool.afterStep, sel']
    have hmemory : (pool.afterStep i out).memory = threadMemory out pool.memory := rfl
    rcases inv with joined | ⟨path, live⟩
    · exact Or.inl (by rw [hreader]; exact joined)
    · have hframe := frame pool i out sel one
      have live' := LiveLoanStable.peer_step live hframe
      refine Or.inr ⟨?_, ?_⟩
      · rw [hreader]
        exact path
      · rw [hreader, hmemory]
        exact live'

/-- Universal safety for every finite interleaving of peers and the getter,
through the actual call join. The guard only forbids scheduling this reader
again after it has returned into its caller; every interleaving before and
including the return step is otherwise arbitrary. -/
theorem ThreadPool.loan_path_scheduled {ι : Type} [DecidableEq ι]
    {p : Prog} {cfg : PointerConfig} {ext : ExtHandler}
    {base : Mem} {loan : BlockSet} {target : ThreadControl} {reader : ι}
    {start finish : ThreadPool ι}
    (entry : LoanControlPath p cfg ext base loan target (start.threads reader))
    (initial : LiveLoanStable loan base (start.threads reader) start.memory)
    (frame : ∀ (pool : ThreadPool ι) (peer : ι) (out : RunState),
      peer ≠ reader →
      Sem.Step p cfg ext ((pool.threads peer).resume pool.memory) out →
      LoanStable loan pool.memory (threadMemory out pool.memory))
    (beforeJoin : ∀ (pool : ThreadPool ι) (i : ι) (out : RunState),
      Sem.Step p cfg ext ((pool.threads i).resume pool.memory) out →
      pool.threads reader = target → i ≠ reader)
    (run : Star (ThreadPool.Step p cfg ext) start finish) :
    LoanPathInvariant p cfg ext base loan target reader finish := by
  refine ThreadPool.prefix_invariant (I := LoanPathInvariant p cfg ext base loan target reader)
    (Or.inr ⟨entry, initial⟩) ?_ run
  intro pool i out inv one
  exact ThreadPool.loan_path_step frame inv one (beforeJoin pool i out one)

/-- No undefined behavior occurs at any prefix of an admitted interleaving up
to and including the reader's join. -/
theorem ThreadPool.loan_path_no_ub {ι : Type} [DecidableEq ι]
    {p : Prog} {cfg : PointerConfig} {ext : ExtHandler}
    {base : Mem} {loan : BlockSet} {target : ThreadControl} {reader : ι}
    {start finish : ThreadPool ι}
    (targetNotUb : target ≠ .ub)
    (entry : LoanControlPath p cfg ext base loan target (start.threads reader))
    (initial : LiveLoanStable loan base (start.threads reader) start.memory)
    (frame : ∀ (pool : ThreadPool ι) (peer : ι) (out : RunState),
      peer ≠ reader →
      Sem.Step p cfg ext ((pool.threads peer).resume pool.memory) out →
      LoanStable loan pool.memory (threadMemory out pool.memory))
    (beforeJoin : ∀ (pool : ThreadPool ι) (i : ι) (out : RunState),
      Sem.Step p cfg ext ((pool.threads i).resume pool.memory) out →
      pool.threads reader = target → i ≠ reader)
    (run : Star (ThreadPool.Step p cfg ext) start finish) :
    finish.threads reader ≠ .ub := by
  have inv := ThreadPool.loan_path_scheduled entry initial frame beforeJoin run
  rcases inv with joined | ⟨path, _⟩
  · intro h
    exact targetNotUb (joined.symm.trans h)
  · intro h
    rw [h] at path
    cases path with
    | done => exact targetNotUb rfl

/-- Schedule any finite number of peers around a `LoanReturn` path.  Peers must
frame the reader's explicit loan; target steps use the path's source-level
read/write proof. -/
theorem ThreadPool.loan_return_scheduled {ι : Type} [DecidableEq ι]
    {p : Prog} {cfg : PointerConfig} {ext : ExtHandler} {v : Val}
    {base : Mem} {loan : BlockSet} {reader : ι}
    {start finish : ThreadPool ι}
    (entry : LoanReturn p cfg ext v base loan (start.threads reader))
    (initial : LiveLoanStable loan base (start.threads reader) start.memory)
    (peerFrame : ∀ (pool : ThreadPool ι) (peer : ι) (out : RunState),
      peer ≠ reader →
      Sem.Step p cfg ext ((pool.threads peer).resume pool.memory) out →
      LoanStable loan pool.memory (threadMemory out pool.memory))
    (run : Star (ThreadPool.Step p cfg ext) start finish) :
    LoanReturn p cfg ext v base loan (finish.threads reader) ∧
      LiveLoanStable loan base (finish.threads reader) finish.memory := by
  let invariant : ThreadPool ι → Prop := fun pool =>
    LoanReturn p cfg ext v base loan (pool.threads reader) ∧
      LiveLoanStable loan base (pool.threads reader) pool.memory
  have preserve : ∀ pool i out, invariant pool →
      Sem.Step p cfg ext ((pool.threads i).resume pool.memory) out →
      invariant (pool.afterStep i out) := by
    intro pool i out ⟨path, live⟩ one
    by_cases selected : i = reader
    · subst i
      have hthread := LoanReturn.advance path live one
      obtain ⟨next, hpath, hnext, hkeep⟩ := hthread
      simpa [invariant, ThreadPool.afterStep, hnext] using ⟨hpath, hkeep⟩
    · have hpeer : LoanStable loan pool.memory (threadMemory out pool.memory) :=
        peerFrame pool i out selected one
      have hreader : (pool.afterStep i out).threads reader = pool.threads reader := by
        have hnot : reader ≠ i := fun eq => selected eq.symm
        simp [ThreadPool.afterStep, hnot]
      have hmemory : (pool.afterStep i out).memory = threadMemory out pool.memory := rfl
      have hlive := LiveLoanStable.peer_step live hpeer
      simp only [invariant, hreader, hmemory]
      exact ⟨by simpa [hreader] using path, by simpa [hreader] using hlive⟩
  have final := ThreadPool.prefix_invariant (I := invariant)
    (initial := ⟨entry, initial⟩) preserve run
  exact final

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

/-- The built-in branch reads one initialized static counter global.  Its value
is preserved across arbitrary scheduled transitions when each transition's
explicit write set excludes that global block. -/
theorem ThreadPool.counter_global_read_stable {ι : Type} [DecidableEq ι]
    {p : Prog} {cfg : PointerConfig} {ext : ExtHandler}
    {start finish : ThreadPool ι} {gb : BlockId}
    (initialized : ∃ blk n,
      start.memory.blocks gb = some blk ∧
      Sem.readVal p.tags start.memory gb 0 (.int .i32) = some (.int .i32 n))
    (frame : ∀ (pool : ThreadPool ι) (i : ι) (out : RunState),
      Sem.Step p cfg ext ((pool.threads i).resume pool.memory) out →
      ∃ writes : BlockSet,
        FramePreserved pool.memory (threadMemory out pool.memory) writes ∧
        ∀ b, b = gb → ¬ writes b)
    (run : Star (ThreadPool.Step p cfg ext) start finish) :
    Sem.readVal p.tags start.memory gb 0 (.int .i32) =
      Sem.readVal p.tags finish.memory gb 0 (.int .i32) := by
  have stable := ThreadPool.loan_frame_invariant
    (loan := fun b => b = gb) (start := start) (finish := finish)
    (initial := fun _ _ _ => rfl)
    (frame := by
      intro pool i out one
      obtain ⟨writes, hframe, hdisjoint⟩ := frame pool i out one
      exact ⟨writes, hframe, hdisjoint⟩)
    run
  obtain ⟨blk, n, hblock, _⟩ := initialized
  have hsame : start.memory.blocks gb = finish.memory.blocks gb :=
    (stable gb rfl (by rw [hblock]; simp)).symm
  exact readVal_eq_of_block_eq p.tags 0 (.int .i32) hsame

/-- Combined data-read theorem for one of the three public counter getters.
The scheduler loan protects exactly the loaded context and its built-in counter
global.  The caller's context may live in heap, stack, or global storage. -/
theorem ThreadPool.counter_getter_observations_stable {ι : Type} [DecidableEq ι]
    {p : Prog} {cfg : PointerConfig} {ext : ExtHandler}
    {start finish : ThreadPool ι} {cb gb : BlockId} (countField : String)
    (loaded : Libpsl.Contract.loadedContextValid p.tags start.memory (.ptr cb 0))
    (initialized : ∃ blk n,
      start.memory.blocks gb = some blk ∧
      Sem.readVal p.tags start.memory gb 0 (.int .i32) = some (.int .i32 n))
    (frame : ∀ (pool : ThreadPool ι) (i : ι) (out : RunState),
      Sem.Step p cfg ext ((pool.threads i).resume pool.memory) out →
      ∃ writes : BlockSet,
        FramePreserved pool.memory (threadMemory out pool.memory) writes ∧
        ∀ b, b = cb ∨ b = gb → ¬ writes b)
    (run : Star (ThreadPool.Step p cfg ext) start finish) :
    Libpsl.Contract.field? p.tags start.memory (.ptr cb 0)
        Libpsl.Contract.ctxTy "dafsa" =
      Libpsl.Contract.field? p.tags finish.memory (.ptr cb 0)
        Libpsl.Contract.ctxTy "dafsa" ∧
    Libpsl.Contract.natField? p.tags start.memory (.ptr cb 0)
        Libpsl.Contract.ctxTy countField =
      Libpsl.Contract.natField? p.tags finish.memory (.ptr cb 0)
        Libpsl.Contract.ctxTy countField ∧
    Sem.readVal p.tags start.memory gb 0 (.int .i32) =
      Sem.readVal p.tags finish.memory gb 0 (.int .i32) := by
  let sourceLoan : BlockSet := fun b => b = cb ∨ b = gb
  have stable := ThreadPool.loan_frame_invariant
    (loan := sourceLoan) (start := start) (finish := finish)
    (initial := fun _ _ _ => rfl)
    (frame := by
      intro pool i out one
      obtain ⟨writes, hframe, hdisjoint⟩ := frame pool i out one
      exact ⟨writes, hframe, fun b hb => hdisjoint b hb⟩)
    run
  have hctxLive : start.memory.blocks cb ≠ none := by
    obtain ⟨ob, blk, hp, hblock, _, _, _⟩ := loaded.1
    have heq : cb = ob := by injection hp
    rw [heq, hblock]
    simp
  obtain ⟨gblk, _, hglobalLive, _⟩ := initialized
  have hctx : start.memory.blocks cb = finish.memory.blocks cb :=
    (stable cb (Or.inl rfl) hctxLive).symm
  have hglobal : start.memory.blocks gb = finish.memory.blocks gb :=
    (stable gb (Or.inr rfl) (by rw [hglobalLive]; simp)).symm
  have hdafsa := field_read_eq_of_block_eq p.tags
    (before := start.memory) (after := finish.memory) (b := cb)
    (off := 0) (ty := Libpsl.Contract.ctxTy) "dafsa" hctx
  have hcount := natField_read_eq_of_block_eq p.tags
    (before := start.memory) (after := finish.memory) (b := cb)
    (off := 0) (ty := Libpsl.Contract.ctxTy) countField hctx
  have hglobalRead := readVal_eq_of_block_eq p.tags 0 (.int .i32) hglobal
  exact ⟨hdafsa, hcount, hglobalRead⟩

private def suffixCountNullPslTy : CTy :=
  .ptr (.const_ (.typedef "psl_ctx_t" (.structTy "psl_ctx_st")))

private def suffixCountNullParam : Param := ⟨"psl", suffixCountNullPslTy⟩

/-- The actual one-argument ABI setup succeeds at any current memory. It uses
the current `nextBlock` and base zero, so this proof has no capacity or
preemption-count side condition. -/
theorem pslSuffixCount_push_null_exists (p : Prog) (m : Mem) (staticEnv : Env) :
    ∃ env' blks' m',
      pushCallParams p.tags m (fun _ => 0) 0 [(suffixCountNullParam, .null)] staticEnv [] =
        some (env', blks', m') ∧
      env' = ("psl", m.nextBlock, suffixCountNullPslTy) :: staticEnv ∧
      blks' = [m.nextBlock] ∧
      Sem.readVal p.tags m' m.nextBlock 0 suffixCountNullPslTy = some .null := by
  let sz := max 1 (sizeofTy p.tags suffixCountNullParam.ty)
  let al := max 1 (alignofTy p.tags suffixCountNullParam.ty)
  have hszEq : sz = 8 := by
    simp [sz, suffixCountNullParam, suffixCountNullPslTy, sizeofTy, sizeofAux]
  have halEq : al = 8 := by
    simp [al, suffixCountNullParam, suffixCountNullPslTy, alignofTy, alignofAux]
  have hsz : sz < ptrDiffLimit := by rw [hszEq]; decide
  have hal : 0 < al := by rw [halEq]; decide
  have hba : (0 : UInt64).toNat % al = 0 := by simp
  let m1 := (m.alloc sz al .rw .stack 0 (fun _ => .undef) hsz hal hba).2
  have hblock : m1.blocks m.nextBlock =
      some ⟨sz, al, .rw, .stack, 0, (fun _ => .undef), hsz, hal, hba⟩ := by
    dsimp [m1]
    exact C99.Proof.alloc_blocks_eq m sz al .rw .stack 0 (fun _ => .undef) hsz hal hba
  have hnc : suffixCountNullParam.ty.stripConst.isConst = false := rfl
  have hptr : suffixCountNullParam.ty.stripConst.unqual =
      .ptr (.const_ (.typedef "psl_ctx_t" (.structTy "psl_ctx_st"))) := rfl
  have halign : Mem.isAligned
      ⟨sz, al, .rw, .stack, 0, (fun _ => .undef), hsz, hal, hba⟩ 0 8 = true := by
    simp [Mem.isAligned]
  have hin : Mem.inBounds
      ⟨sz, al, .rw, .stack, 0, (fun _ => .undef), hsz, hal, hba⟩ 0 8 = true := by
    simp [Mem.inBounds, hszEq]
  obtain ⟨m2, hwrite⟩ := C99.Proof.writeVal_ptr_some hnc hptr hblock rfl halign hin
    (Or.inl rfl)
  have hcons := C99.Proof.pushCallParams_cons (tags := p.tags) (m := m) (m2 := m2)
    (base := fun _ => 0) (idx := 0) (p := suffixCountNullParam) (v := .null)
    (rest := []) (env := staticEnv) (blks := []) hsz hal hba hwrite
  refine ⟨("psl", m.nextBlock, suffixCountNullPslTy) :: staticEnv, [m.nextBlock], m2, ?_, rfl, rfl, ?_⟩
  · calc
      pushCallParams p.tags m (fun _ => 0) 0 [(suffixCountNullParam, .null)] staticEnv [] =
          pushCallParams p.tags m2 (fun _ => 0) 1 []
            ((suffixCountNullParam.name, m.nextBlock, suffixCountNullParam.ty) :: staticEnv) [m.nextBlock] := hcons
      _ = some (("psl", m.nextBlock, suffixCountNullPslTy) :: staticEnv, [m.nextBlock], m2) := by
        simp [suffixCountNullParam]
  · have hread := readVal_writeVal_null_ptr p.tags (before := m1) (after := m2)
      (b := m.nextBlock) (off := 0) (ty := suffixCountNullParam.ty.stripConst) (el := _)
      hnc hptr hblock hwrite
    simpa [suffixCountNullParam, suffixCountNullPslTy, CTy.stripConst] using hread

private def suffixCountNullNegOne : CExpr := .unary .neg (.lit 1)

private def suffixCountNullElse : CStmt :=
  .returnStmt (some suffixCountNullNegOne)

private def suffixCountLoadedNullElse : CStmt :=
  .returnStmt (some (.cond (.arrow (.var "psl") "dafsa") suffixCountNullNegOne
    (.arrow (.var "psl") "nsuffixes")))

private def suffixCountNullInnerIf : CStmt :=
  .ifStmt (.var "psl") suffixCountLoadedNullElse (some suffixCountNullElse)

private def suffixCountNullOuterIf : CStmt :=
  .ifStmt (.binary .eq (.var "psl") (.addrOf (.var "builtin_psl")))
    (.returnStmt (some (.var "_psl_nsuffixes"))) (some suffixCountNullInnerIf)

private def suffixCountNullOuterCtx : ExprCtx :=
  .branch (.returnStmt (some (.var "_psl_nsuffixes"))) suffixCountNullInnerIf

private def suffixCountNullBody : CStmt := pslTU_fn_psl_suffix_count.body

/-- Exact initial control produced by the public `callState` helper for one
NULL suffix-count argument. This exposes the real ABI call expression before
the source function allocates its private parameter slot. -/
theorem pslSuffixCount_null_callState (p : Prog) (caller : Env) (m : Mem)
    (os : OSState)
    (proto : p.fnProtos "psl_suffix_count" = some
      (pslTU_fn_psl_suffix_count.retTy,
        pslTU_fn_psl_suffix_count.params.map (·.ty), false)) :
    callState p caller m os "psl_suffix_count" [.null] = some
      (.running (.expr (.ret (.rval .null .void)
        [.callArgF "psl_suffix_count"
          (.fnPtr pslTU_fn_psl_suffix_count.retTy
            (pslTU_fn_psl_suffix_count.params.map (·.ty)) false) [] []])
        .returnVal []) caller [] m os (.stop pslTU_fn_psl_suffix_count.retTy)) := by
  simp [callState, proto]

private def suffixCountNullRetMinusOne : ExprState :=
  .ret (.rval (.int .i32 (BitVec.ofInt 32 (-1))) (.int .i32)) []

/-- Exact source path for `psl_suffix_count(NULL)`. The reader loads its real
callee parameter slot twice, compares null with the address of `builtin_psl`,
takes the false branch, evaluates the signed `-1` return, and unwinds the
actual call frame. The exit discharges the slot loan only after `freeStack` has
removed it and returns control to the caller's continuation. -/
theorem pslSuffixCount_null_body_path (p : Prog) {ext : ExtHandler}
    {b : BlockId} {m : Mem} {env : Env} {os : OSState}
    {re : Env} {rb : List BlockId} {callFs : List ExprFrame}
    {callCtx : ExprCtx} {callerK : Cont} {gb : BlockId} {gty : CTy}
    (hpsl : env.lookup "psl" = some (b, suffixCountNullPslTy))
    (hglobal : env.lookup "builtin_psl" = some (gb, gty))
    (hblock : m.blocks b ≠ none)
    (hread : Sem.readVal p.tags m b 0 suffixCountNullPslTy = some .null) :
    LoanControlPath p strictPointerConfig ext m (fun x => x = b)
      (.running (.expr (.ret (.rval (.int .i32 (BitVec.ofInt 32 (-1))) (.int .i32)) callFs)
        callCtx []) re rb os callerK)
      (.running (.stmt suffixCountNullBody) env [b] os
        (.callFrame re rb (.int .i32) suffixCountNullBody callFs callCtx callerK)) := by
  let kcall : Cont := .callFrame re rb (.int .i32) suffixCountNullBody callFs callCtx callerK
  let kbody : Cont := .blockEnd env [b] kcall
  let target : ThreadControl :=
    .running (.expr (.ret (.rval (.int .i32 (BitVec.ofInt 32 (-1))) (.int .i32)) callFs)
      callCtx []) re rb os callerK
  have stableRead : ∀ current, LoanStable (fun x => x = b) m current →
      Sem.readVal p.tags current b 0 suffixCountNullPslTy = some .null := by
    intro current stable
    have same := (stable b rfl hblock).symm
    calc
      Sem.readVal p.tags current b 0 suffixCountNullPslTy =
          Sem.readVal p.tags m b 0 suffixCountNullPslTy :=
        (readVal_eq_of_block_eq p.tags 0 suffixCountNullPslTy same).symm
      _ = some .null := hread
  have path : LoanControlPath p strictPointerConfig ext m (fun x => x = b) target
      (.running (.stmt suffixCountNullBody) env [b] os kcall) := by
    have p17 : LoanControlPath p strictPointerConfig ext m (fun x => x = b) target
        (.running (.expr suffixCountNullRetMinusOne .returnVal []) env [] os kbody) := by
      exact LoanControlPath.det_exit (target := target) (det := by
        intro current stable
        refine ⟨.running
          (.expr (.ret (.rval (.int .i32 (BitVec.ofInt 32 (-1))) (.int .i32)) callFs) callCtx [])
          re rb (current.freeStack [b]) os callerK, ?_, ?_⟩
        · change Sem.stepDet p strictPointerConfig
            (.running (.expr (.ret (.rval (.int .i32 (BitVec.ofInt 32 (-1))) (.int .i32)) [])
              .returnVal []) env [] current os
              (.blockEnd env [b] (.callFrame re rb (.int .i32) suffixCountNullBody
                callFs callCtx callerK))) = _
          rfl
        · rfl)
    have p16 : LoanControlPath p strictPointerConfig ext m (fun x => x = b) target
        (.running (.expr (.ret (.rval (.int .i32 1) (.int .i32)) [.unaryF .neg])
          .returnVal []) env [] os kbody) := by
      exact LoanControlPath.det_tick (target := target)
        (det := by intro current stable; rfl) p17
    have p15 : LoanControlPath p strictPointerConfig ext m (fun x => x = b) target
        (.running (.expr (.eval .rval (.lit 1) [.unaryF .neg]) .returnVal []) env [] os kbody) := by
      exact LoanControlPath.det_tick (target := target)
        (det := by intro current stable; rfl) p16
    have p14 : LoanControlPath p strictPointerConfig ext m (fun x => x = b) target
        (.running (.expr (.eval .rval suffixCountNullNegOne []) .returnVal []) env [] os kbody) := by
      exact LoanControlPath.det_tick (target := target)
        (det := by intro current stable; rfl) p15
    have p13 : LoanControlPath p strictPointerConfig ext m (fun x => x = b) target
        (.running (.stmt suffixCountNullElse) env [] os kbody) := by
      exact LoanControlPath.det_tick (target := target)
        (det := by intro current stable; rfl) p14
    have p12 : LoanControlPath p strictPointerConfig ext m (fun x => x = b) target
        (.running (.expr (.ret (.rval .null suffixCountNullPslTy) [])
          (.branch suffixCountLoadedNullElse suffixCountNullElse) []) env [] os kbody) := by
      exact LoanControlPath.det_tick (target := target)
        (det := by intro current stable; rfl) p13
    have p11 : LoanControlPath p strictPointerConfig ext m (fun x => x = b) target
        (.running (.expr (.eval .rval (.var "psl") [])
          (.branch suffixCountLoadedNullElse suffixCountNullElse) []) env [] os kbody) := by
      exact LoanControlPath.det_tick (target := target) (det := by
        intro current stable
        have read := stableRead current stable
        have core := stepExprPure_null_ptr_var p strictPointerConfig env current "psl" []
          hpsl rfl rfl read
        have det : Sem.stepDet p strictPointerConfig
            (.running (.expr (.eval .rval (.var "psl") [])
              (.branch suffixCountLoadedNullElse suffixCountNullElse) []) env [] current os kbody) =
          (Sem.stepExprPure p strictPointerConfig env current [] (.eval .rval (.var "psl") [])).map
            (fun (es', m', mods') => .next (.running
              (.expr es' (.branch suffixCountLoadedNullElse suffixCountNullElse) mods')
              env [] m' os kbody)) := rfl
        rw [det, core]
        rfl) p12
    have p10 : LoanControlPath p strictPointerConfig ext m (fun x => x = b) target
        (.running (.stmt suffixCountNullInnerIf) env [] os kbody) := by
      exact LoanControlPath.det_tick (target := target)
        (det := by intro current stable; rfl) p11
    have p9 : LoanControlPath p strictPointerConfig ext m (fun x => x = b) target
        (.running (.expr (.ret (.rval (.int .i32 0) (.int .i32)) [])
          suffixCountNullOuterCtx []) env [] os kbody) := by
      exact LoanControlPath.det_tick (target := target)
        (det := by intro current stable; rfl) p10
    have p8 : LoanControlPath p strictPointerConfig ext m (fun x => x = b) target
        (.running (.expr (.ret (.rval (addressOf p.fnProtos gb 0 gty).1 (addressOf p.fnProtos gb 0 gty).2)
          [.binRhsF .eq .null suffixCountNullPslTy]) suffixCountNullOuterCtx []) env [] os kbody) := by
      exact LoanControlPath.det_tick (target := target)
        (det := by
          intro current stable
          cases hb : bindingFn? p.fnProtos gty with
          | none => simp only [addressOf, hb, Option.getD_none]; rfl
          | some binding =>
            obtain ⟨v, ft⟩ := binding
            obtain ⟨sym, rfl⟩ := C99.Proof.bindingFn_symbol hb
            simp only [addressOf, hb, Option.getD_some]
            rfl) p9
    have p7 : LoanControlPath p strictPointerConfig ext m (fun x => x = b) target
        (.running (.expr (.ret (.lval gb 0 gty)
          [.addrOfF, .binRhsF .eq .null suffixCountNullPslTy]) suffixCountNullOuterCtx []) env [] os kbody) := by
      exact LoanControlPath.det_tick (target := target)
        (det := by intro current stable; rfl) p8
    have p6 : LoanControlPath p strictPointerConfig ext m (fun x => x = b) target
        (.running (.expr (.eval .lval (.var "builtin_psl")
          [.addrOfF, .binRhsF .eq .null suffixCountNullPslTy]) suffixCountNullOuterCtx []) env [] os kbody) := by
      exact LoanControlPath.det_tick (target := target) (det := by
        intro current stable
        have det : Sem.stepDet p strictPointerConfig
            (.running (.expr (.eval .lval (.var "builtin_psl")
              [.addrOfF, .binRhsF .eq .null suffixCountNullPslTy]) suffixCountNullOuterCtx [])
              env [] current os kbody) =
          (Sem.stepExprPure p strictPointerConfig env current []
            (.eval .lval (.var "builtin_psl")
              [.addrOfF, .binRhsF .eq .null suffixCountNullPslTy])).map
            (fun (es', m', mods') => .next
              (.running (.expr es' suffixCountNullOuterCtx mods') env [] m' os kbody)) := rfl
        rw [det]
        simp [Sem.stepExprPure, hglobal]) p7
    have p5 : LoanControlPath p strictPointerConfig ext m (fun x => x = b) target
        (.running (.expr (.eval .rval (.addrOf (.var "builtin_psl"))
          [.binRhsF .eq .null suffixCountNullPslTy]) suffixCountNullOuterCtx []) env [] os kbody) := by
      exact LoanControlPath.det_tick (target := target)
        (det := by intro current stable; rfl) p6
    have p4 : LoanControlPath p strictPointerConfig ext m (fun x => x = b) target
        (.running (.expr (.ret (.rval .null suffixCountNullPslTy)
          [.binLhsF .eq (.addrOf (.var "builtin_psl"))]) suffixCountNullOuterCtx []) env [] os kbody) := by
      exact LoanControlPath.det_tick (target := target)
        (det := by intro current stable; rfl) p5
    have p3 : LoanControlPath p strictPointerConfig ext m (fun x => x = b) target
        (.running (.expr (.eval .rval (.var "psl")
          [.binLhsF .eq (.addrOf (.var "builtin_psl"))]) suffixCountNullOuterCtx []) env [] os kbody) := by
      exact LoanControlPath.det_tick (target := target) (det := by
        intro current stable
        have read := stableRead current stable
        have core := stepExprPure_null_ptr_var p strictPointerConfig env current "psl"
          [.binLhsF .eq (.addrOf (.var "builtin_psl"))] hpsl rfl rfl read
        have det : Sem.stepDet p strictPointerConfig
            (.running (.expr (.eval .rval (.var "psl")
              [.binLhsF .eq (.addrOf (.var "builtin_psl"))]) suffixCountNullOuterCtx [])
              env [] current os kbody) =
          (Sem.stepExprPure p strictPointerConfig env current []
            (.eval .rval (.var "psl")
              [.binLhsF .eq (.addrOf (.var "builtin_psl"))])).map
            (fun (es', m', mods') => .next
              (.running (.expr es' suffixCountNullOuterCtx mods') env [] m' os kbody)) := rfl
        rw [det, core]
        rfl) p4
    have p2 : LoanControlPath p strictPointerConfig ext m (fun x => x = b) target
        (.running (.expr (.eval .rval
          (.binary .eq (.var "psl") (.addrOf (.var "builtin_psl"))) [])
          suffixCountNullOuterCtx []) env [] os kbody) := by
      exact LoanControlPath.det_tick (target := target)
        (det := by intro current stable; rfl) p3
    have p1 : LoanControlPath p strictPointerConfig ext m (fun x => x = b) target
        (.running (.stmt suffixCountNullOuterIf) env [] os kbody) := by
      exact LoanControlPath.det_tick (target := target)
        (det := by intro current stable; rfl) p2
    have p0 : LoanControlPath p strictPointerConfig ext m (fun x => x = b) target
        (.running (.stmt suffixCountNullBody) env [b] os kcall) := by
      exact LoanControlPath.det_tick (target := target)
        (det := by intro current stable; rfl) p1
    exact p0
  simpa [kcall, suffixCountNullBody, suffixCountNullRetMinusOne, target] using path

/-- From the actual public `callState` control, the internal call is enabled
without a capacity assumption. Its parameter slot is allocated at the current
`nextBlock`, initialized to null, and the post-call body starts the exact
NULL-reader loan path. -/
theorem pslSuffixCount_null_call_enters_body (p : Prog) (caller : Env) (m : Mem)
    (os : OSState) {ext : ExtHandler} {gb : BlockId} {gty : CTy}
    (found : p.fns "psl_suffix_count" = some pslTU_fn_psl_suffix_count)
    (proto : p.fnProtos "psl_suffix_count" = some
      (pslTU_fn_psl_suffix_count.retTy,
        pslTU_fn_psl_suffix_count.params.map (·.ty), false))
    (builtinBinding : (p.fnStatics "psl_suffix_count" ++ p.globalEnv).lookup "builtin_psl" =
      some (gb, gty)) :
    ∃ env' m',
      Sem.Step p strictPointerConfig ext
        (.running (.expr (.ret (.rval .null .void)
          [.callArgF "psl_suffix_count"
            (.fnPtr pslTU_fn_psl_suffix_count.retTy
              (pslTU_fn_psl_suffix_count.params.map (·.ty)) false) [] []])
          .returnVal []) caller [] m os (.stop pslTU_fn_psl_suffix_count.retTy))
        (.running (.stmt suffixCountNullBody) env' [m.nextBlock] m' os
          (.callFrame caller [] pslTU_fn_psl_suffix_count.retTy suffixCountNullBody
            [] .returnVal (.stop pslTU_fn_psl_suffix_count.retTy))) ∧
      env'.lookup "psl" = some (m.nextBlock, suffixCountNullPslTy) ∧
      Sem.readVal p.tags m' m.nextBlock 0 suffixCountNullPslTy = some .null ∧
      LoanControlPath p strictPointerConfig ext m' (fun b => b = m.nextBlock)
        (.running (.expr (.ret
          (.rval (.int .i32 (BitVec.ofInt 32 (-1))) (.int .i32)) []) .returnVal [])
          caller [] os (.stop pslTU_fn_psl_suffix_count.retTy))
        (.running (.stmt suffixCountNullBody) env' [m.nextBlock] os
          (.callFrame caller [] pslTU_fn_psl_suffix_count.retTy suffixCountNullBody
            [] .returnVal (.stop pslTU_fn_psl_suffix_count.retTy))) := by
  have hcallState := pslSuffixCount_null_callState p caller m os proto
  obtain ⟨env', blks', m', hpush, henv, hblks, hnull⟩ :=
    pslSuffixCount_push_null_exists p m (p.fnStatics "psl_suffix_count" ++ p.globalEnv)
  have hparams : pslTU_fn_psl_suffix_count.params = [suffixCountNullParam] := rfl
  have hcoerce : coerceCallArgs m (pslTU_fn_psl_suffix_count.params.map (·.ty)) false
      [(.null, .void)] = some [.null] := by
    simp [coerceCallArgs, hparams, suffixCountNullParam, suffixCountNullPslTy,
      castVal, CTy.unqual, CTy.isVoid, CTy.intKind?]
  have hpushActual : pushCallParams p.tags m (fun _ => 0) 0
      (pslTU_fn_psl_suffix_count.params.zip ([.null].take pslTU_fn_psl_suffix_count.params.length))
      ((p.fnStatics "psl_suffix_count") ++ p.globalEnv) [] = some (env', blks', m') := by
    simpa [hparams, suffixCountNullParam] using hpush
  have hdet : Sem.stepDet p strictPointerConfig
      (.running (.expr (.ret (.rval .null .void)
        [.callArgF "psl_suffix_count"
          (.fnPtr pslTU_fn_psl_suffix_count.retTy
            (pslTU_fn_psl_suffix_count.params.map (·.ty)) false) [] []])
        .returnVal []) caller [] m os (.stop pslTU_fn_psl_suffix_count.retTy)) =
      some (.callFn "psl_suffix_count"
        (.fnPtr pslTU_fn_psl_suffix_count.retTy
          (pslTU_fn_psl_suffix_count.params.map (·.ty)) false)
        [(.null, .void)] [] .returnVal caller [] m os
        (.stop pslTU_fn_psl_suffix_count.retTy)) := rfl
  have hstep : Sem.Step p strictPointerConfig ext
      (.running (.expr (.ret (.rval .null .void)
        [.callArgF "psl_suffix_count"
          (.fnPtr pslTU_fn_psl_suffix_count.retTy
            (pslTU_fn_psl_suffix_count.params.map (·.ty)) false) [] []])
        .returnVal []) caller [] m os (.stop pslTU_fn_psl_suffix_count.retTy))
      (.running (.stmt pslTU_fn_psl_suffix_count.body) env' blks' m' os
        (.callFrame caller [] pslTU_fn_psl_suffix_count.retTy pslTU_fn_psl_suffix_count.body
          [] .returnVal (.stop pslTU_fn_psl_suffix_count.retTy))) :=
    Sem.Step.call_internal hdet found hcoerce hpushActual
  have hslot := hnull
  have hpsl : env'.lookup "psl" = some (m.nextBlock, suffixCountNullPslTy) := by
    rw [henv]
    simp [List.lookup]
  have hglobal : env'.lookup "builtin_psl" = some (gb, gty) := by
    rw [henv]
    simp [List.lookup, builtinBinding]
  have hblock : m'.blocks m.nextBlock ≠ none :=
    readVal_null_ptr_implies_live rfl hnull
  have path := pslSuffixCount_null_body_path p (ext := ext) (os := os)
    (re := caller) (rb := []) (callFs := []) (callCtx := .returnVal)
    (callerK := .stop pslTU_fn_psl_suffix_count.retTy) (gb := gb) (gty := gty)
    hpsl hglobal hblock hnull
  refine ⟨env', m', ?_, hpsl, hnull, ?_⟩
  · simpa [suffixCountNullBody, hblks] using hstep
  · exact path

/-- Every actual operational successor of the public NULL call enters the
same body control with its fresh parameter slot initialized to null. This
handles all valid aligned bases admitted by `call_internal`; base zero is used
only to refute the `call_internal_ub` alternative. -/
theorem pslSuffixCount_null_call_any_step (p : Prog) (caller : Env) (m : Mem)
    (os : OSState) {ext : ExtHandler} {gb : BlockId} {gty : CTy}
    (found : p.fns "psl_suffix_count" = some pslTU_fn_psl_suffix_count)
    (builtinBinding : (p.fnStatics "psl_suffix_count" ++ p.globalEnv).lookup "builtin_psl" =
      some (gb, gty))
    {out : RunState}
    (actual : Sem.Step p strictPointerConfig ext
      (.running (.expr (.ret (.rval .null .void)
        [.callArgF "psl_suffix_count"
          (.fnPtr pslTU_fn_psl_suffix_count.retTy
            (pslTU_fn_psl_suffix_count.params.map (·.ty)) false) [] []])
        .returnVal []) caller [] m os (.stop pslTU_fn_psl_suffix_count.retTy)) out) :
    ∃ env' m', out = .running (.stmt suffixCountNullBody) env' [m.nextBlock] m' os
        (.callFrame caller [] pslTU_fn_psl_suffix_count.retTy suffixCountNullBody
          [] .returnVal (.stop pslTU_fn_psl_suffix_count.retTy)) ∧
      Sem.readVal p.tags m' m.nextBlock 0 suffixCountNullPslTy = some .null ∧
      LoanControlPath p strictPointerConfig ext m' (fun b => b = m.nextBlock)
        (.running (.expr (.ret
          (.rval (.int .i32 (BitVec.ofInt 32 (-1))) (.int .i32)) []) .returnVal [])
          caller [] os (.stop pslTU_fn_psl_suffix_count.retTy))
        (.running (.stmt suffixCountNullBody) env' [m.nextBlock] os
          (.callFrame caller [] pslTU_fn_psl_suffix_count.retTy suffixCountNullBody
            [] .returnVal (.stop pslTU_fn_psl_suffix_count.retTy))) := by
  have hdet : Sem.stepDet p strictPointerConfig
      (.running (.expr (.ret (.rval .null .void)
        [.callArgF "psl_suffix_count"
          (.fnPtr pslTU_fn_psl_suffix_count.retTy
            (pslTU_fn_psl_suffix_count.params.map (·.ty)) false) [] []])
        .returnVal []) caller [] m os (.stop pslTU_fn_psl_suffix_count.retTy)) =
      some (.callFn "psl_suffix_count"
        (.fnPtr pslTU_fn_psl_suffix_count.retTy
          (pslTU_fn_psl_suffix_count.params.map (·.ty)) false)
        [(.null, .void)] [] .returnVal caller [] m os
        (.stop pslTU_fn_psl_suffix_count.retTy)) := rfl
  have hparams : pslTU_fn_psl_suffix_count.params = [suffixCountNullParam] := rfl
  have hpushExists := pslSuffixCount_push_null_exists p m
    (p.fnStatics "psl_suffix_count" ++ p.globalEnv)
  cases actual with
  | @call_internal s1 sym fnTy fn argVals coerced fs ctx env callEnv blks callBlks base m0 m' os0 k hd hfn hc hp =>
    rw [hdet] at hd
    cases hd
    rw [found] at hfn
    cases hfn
    have hc' : coerceCallArgs m (pslTU_fn_psl_suffix_count.params.map (·.ty)) false
        [(.null, .void)] = some [.null] := by
      simp [coerceCallArgs, pslTU_fn_psl_suffix_count,
        castVal, CTy.unqual, CTy.isVoid, CTy.intKind?]
    have hc'' : coerceCallArgs m (pslTU_fn_psl_suffix_count.params.map (·.ty)) false
        [(.null, .void)] = some coerced := by
      simpa [pslTU_fn_psl_suffix_count] using hc
    have hcoerced : coerced = [.null] := by
      rw [hc'] at hc''
      injection hc'' with val_eq
      exact val_eq.symm
    have hpush' : pushCallParams p.tags m base 0
        [(suffixCountNullParam, .null)]
        (p.fnStatics "psl_suffix_count" ++ p.globalEnv) [] =
        some (callEnv, callBlks, m') := by
      simpa [hparams, hcoerced, suffixCountNullParam] using hp
    obtain ⟨b, hb, henv, hblks, hnull⟩ :=
      pushCallParams_single_null_nextBlock p.tags (ptrTy := by rfl) hpush'
    have hblock : m'.blocks m.nextBlock ≠ none :=
      readVal_null_ptr_implies_live rfl (by simpa [hb] using hnull)
    have hpsl : callEnv.lookup "psl" = some (m.nextBlock, suffixCountNullPslTy) := by
      rw [henv, hb]
      simp [List.lookup, suffixCountNullParam, suffixCountNullPslTy]
    have hglobal : callEnv.lookup "builtin_psl" = some (gb, gty) := by
      rw [henv]
      simp [List.lookup, suffixCountNullParam, suffixCountNullPslTy, builtinBinding]
    have hnull' : Sem.readVal p.tags m' m.nextBlock 0 suffixCountNullPslTy = some .null := by
      rw [hb] at hnull
      simpa [suffixCountNullParam, suffixCountNullPslTy, CTy.stripConst] using hnull
    have path := pslSuffixCount_null_body_path p (ext := ext) (os := os)
      (re := caller) (rb := []) (callFs := []) (callCtx := .returnVal)
      (callerK := .stop pslTU_fn_psl_suffix_count.retTy) (gb := gb) (gty := gty)
      hpsl hglobal hblock hnull'
    refine ⟨callEnv, m', ?_, ?_, path⟩
    · change RunState.running (.stmt pslTU_fn_psl_suffix_count.body) callEnv callBlks m' os
        (.callFrame caller [] pslTU_fn_psl_suffix_count.retTy pslTU_fn_psl_suffix_count.body
          [] .returnVal (.stop pslTU_fn_psl_suffix_count.retTy)) = _
      simp [suffixCountNullBody, hblks, hb]
    · exact hnull'
  | @call_internal_ub s1 sym fnTy fn argVals fs ctx env blks m0 os0 k hd hfn hbad =>
    rw [hdet] at hd
    cases hd
    rw [found] at hfn
    cases hfn
    have hcoerce : coerceCallArgs m (pslTU_fn_psl_suffix_count.params.map (·.ty)) false
        [(.null, .void)] = some [.null] := by
      simp [coerceCallArgs, pslTU_fn_psl_suffix_count,
        castVal, CTy.unqual, CTy.isVoid, CTy.intKind?]
    obtain ⟨env', blks', m', hp, _, _, _⟩ := hpushExists
    have hcoerce' : coerceCallArgs m (pslTU_fn_psl_suffix_count.params.map (·.ty))
        pslTU_fn_psl_suffix_count.variadic [(.null, .void)] = some [.null] := by
      simpa [pslTU_fn_psl_suffix_count] using hcoerce
    have hpush : pushCallParams p.tags m (fun _ => 0) 0
        (pslTU_fn_psl_suffix_count.params.zip ([.null].take pslTU_fn_psl_suffix_count.params.length))
        (p.fnStatics "psl_suffix_count" ++ p.globalEnv) [] = some (env', blks', m') := by
      simpa [hparams, suffixCountNullParam] using hp
    exact False.elim (hbad [.null] (fun _ => 0) env' blks' m' hcoerce' hpush)
  | det hd | det_ub hd | readUndefInt hd | strLit hd | localDecl hd | localDecl_ub hd =>
    rw [hdet] at hd
    cases hd
  | call_ext hd hnfn _ _ _ | call_ext_ub hd hnfn _ =>
    rw [hdet] at hd
    cases hd
    rw [found] at hnfn
    cases hnfn

/-- A top-level NULL getter's actual call step preserves every pre-existing
block. The proof follows `Sem.Step.call_internal` into the real
`pushCallParams`, and uses `LocalFrameMem.init` for the empty caller stack.
This supplies the source-derived ownership fact used when sibling readers
allocate distinct private parameter blocks. -/
theorem pslSuffixCount_null_call_step_preserves_old_block (p : Prog) (caller : Env)
    (m : Mem) (os : OSState) {ext : ExtHandler}
    (found : p.fns "psl_suffix_count" = some pslTU_fn_psl_suffix_count)
    {out : RunState}
    (actual : Sem.Step p strictPointerConfig ext
      (.running (.expr (.ret (.rval .null .void)
        [.callArgF "psl_suffix_count"
          (.fnPtr pslTU_fn_psl_suffix_count.retTy
            (pslTU_fn_psl_suffix_count.params.map (·.ty)) false) [] []])
        .returnVal []) caller [] m os (.stop pslTU_fn_psl_suffix_count.retTy)) out)
    {oldBlock : BlockId} (old : oldBlock < m.nextBlock) :
    (threadMemory out m).blocks oldBlock = m.blocks oldBlock := by
  have hdet : Sem.stepDet p strictPointerConfig
      (.running (.expr (.ret (.rval .null .void)
        [.callArgF "psl_suffix_count"
          (.fnPtr pslTU_fn_psl_suffix_count.retTy
            (pslTU_fn_psl_suffix_count.params.map (·.ty)) false) [] []])
        .returnVal []) caller [] m os (.stop pslTU_fn_psl_suffix_count.retTy)) =
      some (.callFn "psl_suffix_count"
        (.fnPtr pslTU_fn_psl_suffix_count.retTy
          (pslTU_fn_psl_suffix_count.params.map (·.ty)) false)
        [(.null, .void)] [] .returnVal caller [] m os
        (.stop pslTU_fn_psl_suffix_count.retTy)) := rfl
  have hparams : pslTU_fn_psl_suffix_count.params = [suffixCountNullParam] := rfl
  cases actual with
  | @call_internal s1 sym fnTy fn argVals coerced fs ctx env callEnv blks callBlks base m0 m' os0 k hd hfn hc hp =>
    rw [hdet] at hd
    cases hd
    rw [found] at hfn
    cases hfn
    have hc' : coerceCallArgs m (pslTU_fn_psl_suffix_count.params.map (·.ty)) false
        [(.null, .void)] = some [.null] := by
      simp [coerceCallArgs, pslTU_fn_psl_suffix_count,
        castVal, CTy.unqual, CTy.isVoid, CTy.intKind?]
    have hc'' : coerceCallArgs m (pslTU_fn_psl_suffix_count.params.map (·.ty)) false
        [(.null, .void)] = some coerced := by
      simpa [pslTU_fn_psl_suffix_count] using hc
    have hcoerced : coerced = [.null] := by
      rw [hc'] at hc''
      injection hc'' with valueEq
      exact valueEq.symm
    have hpush : pushCallParams p.tags m base 0 [(suffixCountNullParam, .null)]
        (p.fnStatics "psl_suffix_count" ++ p.globalEnv) [] = some (callEnv, callBlks, m') := by
      simpa [hparams, hcoerced, suffixCountNullParam] using hp
    change m'.blocks oldBlock = m.blocks oldBlock
    exact pushCallParams_preserves_old_block (C99.Proof.LocalFrameMem.init m) hpush old
  | @call_internal_ub s1 sym fnTy fn argVals fs ctx env blks m0 os0 k hd hfn hbad =>
    rw [hdet] at hd
    cases hd
    rw [found] at hfn
    cases hfn
    obtain ⟨env', blks', m', hpush, _, _, _⟩ :=
      pslSuffixCount_push_null_exists p m (p.fnStatics "psl_suffix_count" ++ p.globalEnv)
    have hc : coerceCallArgs m (pslTU_fn_psl_suffix_count.params.map (·.ty))
        pslTU_fn_psl_suffix_count.variadic [(.null, .void)] = some [.null] := by
      simp [coerceCallArgs, pslTU_fn_psl_suffix_count,
        castVal, CTy.unqual, CTy.isVoid, CTy.intKind?]
    have hp : pushCallParams p.tags m (fun _ => 0) 0
        (pslTU_fn_psl_suffix_count.params.zip
          ([.null].take pslTU_fn_psl_suffix_count.params.length))
        (p.fnStatics "psl_suffix_count" ++ p.globalEnv) [] = some (env', blks', m') := by
      simpa [hparams, suffixCountNullParam] using hpush
    exact False.elim (hbad [.null] (fun _ => 0) env' blks' m' hc hp)
  | det hd | det_ub hd | readUndefInt hd | strLit hd | localDecl hd | localDecl_ub hd =>
    rw [hdet] at hd
    cases hd
  | call_ext hd hnfn _ _ _ | call_ext_ub hd hnfn _ =>
    rw [hdet] at hd
    cases hd
    rw [found] at hnfn
    cases hnfn

/-- Peer steps before the getter is selected preserve its public control.
The subsequent internal-call step is proved against the current shared memory,
so the fresh stack identity is `finish.memory.nextBlock`, including after any
number of prior allocations by the peers. -/
theorem ThreadPool.pslSuffixCount_null_after_peer_prefix {ι : Type} [DecidableEq ι]
    {p : Prog} {ext : ExtHandler} {reader : ι}
    {start peers : ThreadPool ι} {caller : Env} {os : OSState}
    {gb : BlockId} {gty : CTy} {out : RunState}
    (found : p.fns "psl_suffix_count" = some pslTU_fn_psl_suffix_count)
    (builtinBinding : (p.fnStatics "psl_suffix_count" ++ p.globalEnv).lookup "builtin_psl" =
      some (gb, gty))
    (publicControl : start.threads reader =
      .running (.expr (.ret (.rval .null .void)
        [.callArgF "psl_suffix_count"
          (.fnPtr pslTU_fn_psl_suffix_count.retTy
            (pslTU_fn_psl_suffix_count.params.map (·.ty)) false) [] []])
        .returnVal []) caller [] os (.stop pslTU_fn_psl_suffix_count.retTy))
    (peerRun : Star (ThreadPool.PeerStep p strictPointerConfig ext reader) start peers)
    (call : Sem.Step p strictPointerConfig ext
      ((peers.threads reader).resume peers.memory) out) :
    ∃ env' m', out = .running (.stmt suffixCountNullBody) env' [peers.memory.nextBlock] m' os
        (.callFrame caller [] pslTU_fn_psl_suffix_count.retTy suffixCountNullBody
          [] .returnVal (.stop pslTU_fn_psl_suffix_count.retTy)) ∧
      Sem.readVal p.tags m' peers.memory.nextBlock 0 suffixCountNullPslTy = some .null ∧
      LoanControlPath p strictPointerConfig ext m' (fun b => b = peers.memory.nextBlock)
        (.running (.expr (.ret
          (.rval (.int .i32 (BitVec.ofInt 32 (-1))) (.int .i32)) []) .returnVal [])
          caller [] os (.stop pslTU_fn_psl_suffix_count.retTy))
        (.running (.stmt suffixCountNullBody) env' [peers.memory.nextBlock] os
          (.callFrame caller [] pslTU_fn_psl_suffix_count.retTy suffixCountNullBody
            [] .returnVal (.stop pslTU_fn_psl_suffix_count.retTy))) := by
  have same := ThreadPool.peer_prefix_reader_unchanged peerRun
  rw [same, publicControl] at call
  exact pslSuffixCount_null_call_any_step p caller peers.memory os found builtinBinding call

/-- A cohort may take any finite sequence of disjoint peer steps before the
actual NULL getter runs. The getter then executes its exact source path, frees
its private parameter slot, and rejoins the caller with signed `-1`. The only
peer obligation is preserving that live callee stack block during the prefix. -/
theorem ThreadPool.pslSuffixCount_null_peer_prefix {ι : Type} [DecidableEq ι]
    {p : Prog} {ext : ExtHandler} {reader : ι}
    {start peers : ThreadPool ι} {b gb : BlockId} {env : Env}
    {os : OSState} {re : Env} {rb : List BlockId}
    {callFs : List ExprFrame} {callCtx : ExprCtx} {callerK : Cont} {gty : CTy}
    (bodyControl : start.threads reader =
      .running (.stmt suffixCountNullBody) env [b] os
        (.callFrame re rb (.int .i32) suffixCountNullBody callFs callCtx callerK))
    (pslBinding : env.lookup "psl" = some (b, suffixCountNullPslTy))
    (builtinBinding : env.lookup "builtin_psl" = some (gb, gty))
    (nullSlot : Sem.readVal p.tags start.memory b 0 suffixCountNullPslTy = some .null)
    (frame : ∀ (pool : ThreadPool ι) (peer : ι) (out : RunState),
      peer ≠ reader →
      Sem.Step p strictPointerConfig ext ((pool.threads peer).resume pool.memory) out →
      LoanStable (fun x => x = b) pool.memory (threadMemory out pool.memory))
    (peerRun : Star (ThreadPool.PeerStep p strictPointerConfig ext reader) start peers) :
    ∃ finish, Star (ThreadPool.Step p strictPointerConfig ext) start finish ∧
      finish.threads reader =
        .running (.expr (.ret
          (.rval (.int .i32 (BitVec.ofInt 32 (-1))) (.int .i32)) callFs) callCtx [])
          re rb os callerK := by
  have hblock : start.memory.blocks b ≠ none :=
    readVal_null_ptr_implies_live rfl nullSlot
  have path := pslSuffixCount_null_body_path p (ext := ext) (os := os)
    (re := re) (rb := rb) (callFs := callFs) (callCtx := callCtx)
    (callerK := callerK) (gb := gb) (gty := gty)
    pslBinding builtinBinding hblock nullSlot
  have live : LiveLoanStable (fun x => x = b) start.memory (start.threads reader) start.memory := by
    rw [bodyControl]
    exact fun _ _ _ => rfl
  have hpath : LoanControlPath p strictPointerConfig ext start.memory (fun x => x = b)
      (.running (.expr (.ret
        (.rval (.int .i32 (BitVec.ofInt 32 (-1))) (.int .i32)) callFs) callCtx [])
        re rb os callerK) (start.threads reader) := by
    rw [bodyControl]
    exact path
  exact ThreadPool.peer_prefix_then_loan_control_path hpath live frame peerRun

/-- Every finite interleaving of the actual NULL getter is free of reader UB
through its caller join. Unlike `pslSuffixCount_null_peer_prefix`, reader
steps may be interspersed with arbitrary peer steps. After the join, the
caller is outside this getter proof, so the schedule guard forbids selecting
the reader again. -/
theorem ThreadPool.pslSuffixCount_null_interleaved_no_ub {ι : Type} [DecidableEq ι]
    {p : Prog} {ext : ExtHandler} {reader : ι}
    {start finish : ThreadPool ι} {b gb : BlockId} {env : Env}
    {os : OSState} {re : Env} {rb : List BlockId}
    {callFs : List ExprFrame} {callCtx : ExprCtx} {callerK : Cont} {gty : CTy}
    (bodyControl : start.threads reader =
      .running (.stmt suffixCountNullBody) env [b] os
        (.callFrame re rb (.int .i32) suffixCountNullBody callFs callCtx callerK))
    (pslBinding : env.lookup "psl" = some (b, suffixCountNullPslTy))
    (builtinBinding : env.lookup "builtin_psl" = some (gb, gty))
    (nullSlot : Sem.readVal p.tags start.memory b 0 suffixCountNullPslTy = some .null)
    (frame : ∀ (pool : ThreadPool ι) (peer : ι) (out : RunState),
      peer ≠ reader →
      Sem.Step p strictPointerConfig ext ((pool.threads peer).resume pool.memory) out →
      LoanStable (fun x => x = b) pool.memory (threadMemory out pool.memory))
    (beforeJoin : ∀ (pool : ThreadPool ι) (i : ι) (out : RunState),
      Sem.Step p strictPointerConfig ext ((pool.threads i).resume pool.memory) out →
      pool.threads reader =
        .running (.expr (.ret
          (.rval (.int .i32 (BitVec.ofInt 32 (-1))) (.int .i32)) callFs) callCtx [])
          re rb os callerK → i ≠ reader)
    (run : Star (ThreadPool.Step p strictPointerConfig ext) start finish) :
    finish.threads reader ≠ .ub := by
  have hblock : start.memory.blocks b ≠ none :=
    readVal_null_ptr_implies_live rfl nullSlot
  have path := pslSuffixCount_null_body_path p (ext := ext) (os := os)
    (re := re) (rb := rb) (callFs := callFs) (callCtx := callCtx)
    (callerK := callerK) (gb := gb) (gty := gty)
    pslBinding builtinBinding hblock nullSlot
  have live : LiveLoanStable (fun x => x = b) start.memory (start.threads reader) start.memory := by
    rw [bodyControl]
    exact fun _ _ _ => rfl
  have hpath : LoanControlPath p strictPointerConfig ext start.memory (fun x => x = b)
      (.running (.expr (.ret
        (.rval (.int .i32 (BitVec.ofInt 32 (-1))) (.int .i32)) callFs) callCtx [])
        re rb os callerK) (start.threads reader) := by
    rw [bodyControl]
    exact path
  exact ThreadPool.loan_path_no_ub (by simp) hpath live frame beforeJoin run

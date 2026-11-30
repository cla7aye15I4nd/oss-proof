import Zlib.Proof.Gzread.Rd.Loop.Loop5

/-! # `gz_read` loop: the loop-head invariant, its measure, and its establishment at the loop entry
(`Zlib.Proof.GzreadRdLoop6`) -/

namespace Zlib.Proof.GzreadRd
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof Zlib.Proof.GzlibCore
set_option maxRecDepth 200000

/-- A block disjoint from the owned blocks, `errno`, the `strerror` buffer and the extra set is unchanged. -/
theorem gzrd_block_eq_of_step {cX : Bool} {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m m' : Mem} {os os' : OSState} {gw gw' : GzWitness} {X : BlockSet} {bb : BlockId}
    (F : FrozenGzReadStepPostCore cX prog gEnv m0 os0 m os gw X m' os' gw')
    (hd : ¬ (bb ∈ gw.ownedList ∨ bb = os.errnoBlk ∨ os.strerrorBlk = some bb)) (hX : ¬ X bb)
    (hS : (m.blocks bb).isSome = true) : m'.blocks bb = m.blocks bb := by
  have hnew := F.1.2.2.2.2.2.2.2.1
  have hstr2 := F.1.2.2.2.2.2.2.2.2.2.1
  have hfp := F.1.2.2.2.2.2.2.2.2.2.2.1
  refine hfp.1 bb hS (fun hA => ?_)
  rcases hA with h | h | h | h | h | h
  · exact hd (Or.inl h)
  · by_cases h0 : bb ∈ gw.ownedList
    · exact hd (Or.inl h0)
    · have := hnew bb h h0; rw [Option.isNone_iff_eq_none] at this; rw [this] at hS; cases hS
  · exact hX h
  · exact hd (Or.inr (Or.inl h))
  · exact hd (Or.inr (Or.inr h))
  · rcases hstr2 bb h with h1 | h1
    · exact hd (Or.inr (Or.inr h1))
    · rw [Option.isNone_iff_eq_none] at h1; rw [h1] at hS; cases hS

/-- Facts at a loop head of `gz_read`, relative to the loop entry `(m2, os2, gw2)`. -/
def GzrdReadHead (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (bb : BlockId) (boff : Int64)
    (len0 : BitVec 64) (bid : BlockId) (m2 : Mem) (os2 : OSState) (gw2 : GzWitness)
    (m1 : Mem) (os1 : OSState) (gw1 : GzWitness) (got len : BitVec 64) (boffC : Int64) : Prop :=
  GzReadStepPre prog gEnv m0 os0 m1 os1 gw1 ∧
  FrozenGzReadStepPost prog gEnv m0 os0 m2 os2 gw2 (fun b => b = bb ∨ b = bid) m1 os1 gw1 ∧
  (∀ rb, os2.readBudget = some rb → ∃ rb', os1.readBudget = some rb' ∧ rb' ≤ rb) ∧
  (os2.readBudget.isSome = true → os1.readBudget.isSome = true) ∧
  (GzStateInv prog.tags gEnv m2 gw2 → GzStateInv prog.tags gEnv m1 gw1 ∨
    readIntField? prog.tags m1 (.ptr gw1.gzBid 0) "gzFile_s" "pos" = some (2 ^ 63 - 1)) ∧
  got.toNat + len.toNat = len0.toNat ∧ 0 < len.toNat ∧ boffC.toInt = boff.toInt + got.toNat ∧
  (got.toNat = 0 ∨ Readable m1 (.ptr bb boff) got.toNat) ∧
  PreservesOutsideRange m2 m1 bb boff len0.toNat ∧
  Writable m1 (.ptr bb boffC) len.toNat ∧
  ¬ (bb ∈ gw1.ownedList ∨ bb = os1.errnoBlk ∨ os1.strerrorBlk = some bb ∨ bb = bid) ∧
  GzrdSlotOK m1 bid ∧ readIntField? prog.tags m1 (.ptr gw1.gzBid 0) "gz_state" "skip" = some 0

/-- The loop invariant on symbolic states (`s0` is the loop-entry state). -/
def GzrdReadLoopCore (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (s0 s : SymState) : Prop :=
  ∃ (gw2 : GzWitness) (bb : BlockId) (boff : Int64) (len0 : BitVec 64) (bid : BlockId),
    s0.regs = gzrdReadRegs gw2.gzBid (.ptr bb boff) len0 (.int .u64 0) (.int .i32 0) ∧
    s0.stack = [("n", bid, .int .u32)] ∧ GzReadStepPre prog gEnv m0 os0 s0.mem s0.os gw2 ∧
    ∃ (gw1 : GzWitness) (got len : BitVec 64) (boffC : Int64),
      s.regs = gzrdReadRegs gw2.gzBid (.ptr bb boffC) len (.int .u64 got) (.int .i32 0) ∧
      s.stack = s0.stack ∧
      GzrdReadHead prog gEnv m0 os0 bb boff len0 bid s0.mem s0.os gw2 s.mem s.os gw1 got len boffC

/-- Loop phase: `0` with buffered output or at end of input, `1` for `LOOK` / `COPY`, `2` for `GZIP`. -/
def gzrdReadPhase (tags : TypeEnv) (m : Mem) (gz : BlockId) : Nat :=
  if readNatField? tags m (.ptr gz 0) "gzFile_s" "have" ≠ some 0 ∨
      (readIntField? tags m (.ptr gz 0) "gz_state" "eof" ≠ some 0 ∧
        readNatField? tags m (.ptr gz 136) "z_stream_s" "avail_in" = some 0) then 0
  else if readIntField? tags m (.ptr gz 0) "gz_state" "how" = some 2 then 2 else 1

def gzrdReadMeasN (rb len phase : Nat) : Nat := rb * 2 ^ 70 + 4 * len + phase

def gzrdReadMeas (prog : Prog) (s : SymState) : Nat :=
  match s.regs with
  | [_, _, ("len", .int .u64 l, _), _, ("state", .ptr gz _, _)] =>
    gzrdReadMeasN (s.os.readBudget.getD 0) l.toNat (gzrdReadPhase prog.tags s.mem gz)
  | _ => 0

def gzrdReadInvS (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) : SymState → Nat → SymState → Prop :=
  fun s0 _ s => GzrdReadLoopCore prog gEnv m0 os0 s0 s

def gzrdReadInvT (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) : SymState → Nat → SymState → Prop :=
  fun s0 n s => GzrdReadLoopCore prog gEnv m0 os0 s0 s ∧ n = gzrdReadMeas prog s

end Zlib.Proof.GzreadRd

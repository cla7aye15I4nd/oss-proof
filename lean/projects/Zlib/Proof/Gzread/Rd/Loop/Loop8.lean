import Zlib.Proof.Gzread.Rd.Loop.Loop7

/-! # `gz_read` loop: `GzrdReadLoopObl` from the one-iteration obligation, and the iteration reduced through
`n = (unsigned)-1; if (n > len) n = (unsigned)len; n = gz_room(state, n);` to `GzrdReadAfterRoomObl`
(`Zlib.Proof.GzreadRdLoop8`) -/

namespace Zlib.Proof.GzreadRd
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof Zlib.Proof.GzlibCore
set_option maxRecDepth 200000

def gzrdReadInv (strict : Bool) (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) :
    SymState → Nat → SymState → Prop :=
  if strict then gzrdReadInvT prog gEnv m0 os0 else gzrdReadInvS prog gEnv m0 os0

/-- The entry data of the loop (as provided by `GzrdReadLoopVC`). -/
def GzrdReadEntry (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (m : Mem) (os : OSState) (gw : GzWitness)
    (bufPtr : Val) (len : BitVec 64) (bid : BlockId) (mA m2 : Mem) (os2 : OSState) (gw2 : GzWitness) : Prop :=
  GzReadPre prog gEnv m0 os0 m os [.ptr gw.gzBid 0, bufPtr, .int .u64 len] ∧ GzReadStepPre prog gEnv m0 os0 m os gw ∧
  len ≠ 0 ∧ StackSlotExt [bid] m mA ∧ GzrdSkipInv prog gEnv m0 os0 mA os gw m2 os2 gw2

/-- One iteration of the `gz_read` loop at a loop head `s1`. -/
def GzrdReadIterObl (strict : Bool) (prog : Prog) (contracts : ContractEnv) (gEnv : Env) (m0 : Mem) (os0 : OSState) :
    Prop :=
  ∀ m os (gw : GzWitness) bufPtr len bid mA m2 os2 gw2,
    GzrdReadEntry prog gEnv m0 os0 m os gw bufPtr len bid mA m2 os2 gw2 → (strict = true → os.readBudget.isSome = true) →
    ∀ n s1, (if strict then gzrdReadInv strict prog gEnv m0 os0
          { regs := gzrdReadRegs gw.gzBid bufPtr len (.int .u64 0) (.int .i32 0), stack := [("n", bid, .int .u32)],
            mem := m2, os := os2 } n s1
        else n = 0 ∧ gzrdReadInv strict prog gEnv m0 os0
          { regs := gzrdReadRegs gw.gzBid bufPtr len (.int .u64 0) (.int .i32 0), stack := [("n", bid, .int .u32)],
            mem := m2, os := os2 } 0 s1) →
      vcStmtGen strict prog zlibPointerConfig contracts gEnv gzrdLenTy
        (gzrdReadLoopK strict prog contracts gEnv (gzrdReadInv strict prog gEnv m0 os0) (gzrdReadMeas prog)
          (gzrdKBlk5 (fnEntryPost gzreadTU_fn_gz_read (FrozenGzReadPostCohSH prog gEnv m0 os0) m os
            [.ptr gw.gzBid 0, bufPtr, .int .u64 len]))
          { regs := gzrdReadRegs gw.gzBid bufPtr len (.int .u64 0) (.int .i32 0), stack := [("n", bid, .int .u32)],
            mem := m2, os := os2 } n)
        s1 (gzrdReadLoopBody (gzrdReadInv strict prog gEnv m0 os0) (gzrdReadMeas prog))

theorem gzrd_read_loopObl {strict : Bool} {prog : Prog} {contracts : ContractEnv} {gEnv : Env}
    {m0 : Mem} {os0 : OSState} (HIt : GzrdReadIterObl strict prog contracts gEnv m0 os0) :
    GzrdReadLoopObl strict prog contracts gEnv m0 os0 (gzrdReadInv strict prog gEnv m0 os0) (gzrdReadMeas prog) := by
  intro m os gw bufPtr len hpre hst hbud hne bid hle base hba hsz hal m2 os2 gw2 I hsk
  have hslot := gzrd_slot (init := fun _ => .undef) hle hsz hal hba
  refine gzrd_read_loop ?_ (fun n s1 hn => HIt m os gw bufPtr len bid _ m2 os2 gw2 ⟨hpre, hst, hne, hslot, I⟩ hbud n s1 hn)
  obtain ⟨bb, boff, _, hcore⟩ := gzrd_readCore_init hle hba hsz hal hpre hst hne I hsk
  cases strict
  · exact hcore
  · exact ⟨hcore, rfl⟩

end Zlib.Proof.GzreadRd

import Zlib.Proof.Gzread.Rd.Loop.Loop11

/-! # `gz_read` loop: one iteration reduced through `n = (unsigned)-1; if (n > len) n = (unsigned)len;
n = gz_room(state, n);` to the obligation `GzrdReadAfterRoomObl` (`Zlib.Proof.GzreadRdLoop12`) -/

namespace Zlib.Proof.GzreadRd
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof Zlib.Proof.GzlibCore
set_option maxRecDepth 200000

/-- The loop body block's continuation (5 registers, the slot `n`). -/
def gzrdBlk51 (k : ContPost) : ContPost :=
  { normal := fun s' => k.normal (s'.exitBlock 5 1)
    onBreak := fun s' => k.onBreak (s'.exitBlock 5 1)
    onContinue := fun s' => k.onContinue (s'.exitBlock 5 1)
    onReturn := k.onReturn
    onGoto := fun lbl s' => k.onGoto lbl (s'.exitBlock 5 1) }

/-- The stack slot is not a block of the initial memory. -/
theorem gzrd_m0_none {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {m : Mem} {os : OSState}
    {bid : BlockId} (hlib : LibGlobalsOk prog gEnv m0 os0 m os) (hb : m.blocks bid = none) :
    (m0.blocks bid).isNone = true := by
  cases hm0 : m0.blocks bid with
  | none => rfl
  | some blk =>
    exfalso
    obtain ⟨eblk, heb, _⟩ := hlib.2.2.errnoValid
    have hne : bid ≠ os0.errnoBlk := fun he => by
      rw [← hlib.2.2.errnoBlkEq] at he; subst he; rw [heb] at hb; cases hb
    have := hlib.2.2.roGlobals bid (by simp [hm0]) hne
    rw [hb, hm0] at this; cases this

/-- The rest of one iteration after `n = gz_room(state, n);`, at an explicit state. -/
def GzrdReadAfterRoomObl (strict : Bool) (prog : Prog) (contracts : ContractEnv) (gEnv : Env) (m0 : Mem)
    (os0 : OSState) : Prop :=
  ∀ m os (gw : GzWitness) (bb : BlockId) (boff : Int64) len bid mA m2 os2 gw2,
    GzrdReadEntry prog gEnv m0 os0 m os gw (.ptr bb boff) len bid mA m2 os2 gw2 →
    (strict = true → os.readBudget.isSome = true) →
    ∀ (n : Nat) (gw1 : GzWitness) (got lenC : BitVec 64) (boffC : Int64) (m1 : Mem) (os1 : OSState),
      (strict = true → n = gzrdReadMeas prog
        { regs := gzrdReadRegs gw.gzBid (.ptr bb boffC) lenC (.int .u64 got) (.int .i32 0),
          stack := [("n", bid, .int .u32)], mem := m1, os := os1 }) →
    ∀ (mR : Mem) (r : BitVec 32),
      GzrdReadHead prog gEnv m0 os0 bb boff len bid m2 os2 gw2 mR os1 gw1 got lenC boffC →
      MemMutRange m1 mR bid 0 4 →
      Sem.readVal prog.tags mR bid 0 (.int .u32) = some (.int .u32 r) → r.toNat ≤ min lenC.toNat (2 ^ 32 - 1) →
      (∀ xPos, readIntField? prog.tags mR (.ptr gw.gzBid 0) "gzFile_s" "pos" = some xPos →
        xPos + (r.toNat : Int) ≤ 2 ^ 63 - 1) →
      (r.toNat < min lenC.toNat (2 ^ 32 - 1) → ∀ xPos,
        readIntField? prog.tags mR (.ptr gw.gzBid 0) "gzFile_s" "pos" = some xPos →
        0 < xPos ∧ xPos + (r.toNat : Int) = 2 ^ 63 - 1) →
      vcStmtListGen strict prog zlibPointerConfig contracts gEnv gzrdLenTy
        (gzrdBlk51 (gzrdReadLoopK strict prog contracts gEnv (gzrdReadInv strict prog gEnv m0 os0) (gzrdReadMeas prog)
          (gzrdKBlk5 (fnEntryPost gzreadTU_fn_gz_read (FrozenGzReadPostCohSH prog gEnv m0 os0) m os
            [.ptr gw.gzBid 0, .ptr bb boff, .int .u64 len]))
          { regs := gzrdReadRegs gw.gzBid (.ptr bb boff) len (.int .u64 0) (.int .i32 0),
            stack := [("n", bid, .int .u32)], mem := m2, os := os2 } n))
        { regs := gzrdReadRegs gw.gzBid (.ptr bb boffC) lenC (.int .u64 got) (.int .i32 0),
          stack := [("n", bid, .int .u32)], mem := mR, os := os1 }
        (gzrdS4 :: gzrdS5 :: gzrdAcct)

end Zlib.Proof.GzreadRd

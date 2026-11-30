import Zlib.Proof.Gzread.Rd.Loop.Loop18

/-! # `gz_read` loop: the back edge (`normal` and `continue`) from loop-head facts or exit facts
(`Zlib.Proof.GzreadRdLoop19`) -/

namespace Zlib.Proof.GzreadRd
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof Zlib.Proof.GzlibCore
set_option maxRecDepth 200000

theorem gzrd_read_next {strict : Bool} {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {contracts : ContractEnv} (HX : GzrdReadExitObl strict prog contracts gEnv m0 os0)
    {m : Mem} {os : OSState} {gw : GzWitness} {bb : BlockId} {boff : Int64} {len : BitVec 64} {bid : BlockId}
    {mA m2 : Mem} {os2 : OSState} {gw2 : GzWitness}
    (E : GzrdReadEntry prog gEnv m0 os0 m os gw (.ptr bb boff) len bid mA m2 os2 gw2) {n : Nat}
    {gwX : GzWitness} {gotX lenX : BitVec 64} {boffX : Int64} {errX : BitVec 32} {mX : Mem} {osX : OSState}
    (HN : lenX ≠ 0 → errX = 0 →
      GzrdReadHead prog gEnv m0 os0 bb boff len bid m2 os2 gw2 mX osX gwX gotX lenX boffX ∧
      (strict = true → gzrdReadMeas prog
        { regs := gzrdReadRegs gw.gzBid (.ptr bb boffX) lenX (.int .u64 gotX) (.int .i32 0),
          stack := [("n", bid, .int .u32)], mem := mX, os := osX } < n))
    (HF : (lenX = 0 ∨ errX ≠ 0) →
      GzrdReadExitFacts prog gEnv m0 os0 bb boff len bid m2 os2 gw2 mX osX gwX gotX lenX boffX) :
    (gzrdReadLoopK strict prog contracts gEnv (gzrdReadInv strict prog gEnv m0 os0) (gzrdReadMeas prog)
        (gzrdKBlk5 (fnEntryPost gzreadTU_fn_gz_read (FrozenGzReadPostCohSH prog gEnv m0 os0) m os
          [.ptr gw.gzBid 0, .ptr bb boff, .int .u64 len]))
        { regs := gzrdReadRegs gw.gzBid (.ptr bb boff) len (.int .u64 0) (.int .i32 0),
          stack := [("n", bid, .int .u32)], mem := m2, os := os2 } n).normal
      { regs := gzrdReadRegs gw.gzBid (.ptr bb boffX) lenX (.int .u64 gotX) (.int .i32 errX),
        stack := [("n", bid, .int .u32)], mem := mX, os := osX } ∧
    (gzrdReadLoopK strict prog contracts gEnv (gzrdReadInv strict prog gEnv m0 os0) (gzrdReadMeas prog)
        (gzrdKBlk5 (fnEntryPost gzreadTU_fn_gz_read (FrozenGzReadPostCohSH prog gEnv m0 os0) m os
          [.ptr gw.gzBid 0, .ptr bb boff, .int .u64 len]))
        { regs := gzrdReadRegs gw.gzBid (.ptr bb boff) len (.int .u64 0) (.int .i32 0),
          stack := [("n", bid, .int .u32)], mem := m2, os := os2 } n).onContinue
      { regs := gzrdReadRegs gw.gzBid (.ptr bb boffX) lenX (.int .u64 gotX) (.int .i32 errX),
        stack := [("n", bid, .int .u32)], mem := mX, os := osX } := by
  have hgz2 : gw2.gzBid = gw.gzBid := E.2.2.2.2.2.1.1.2.2.1
  have hst2 := E.2.2.2.2.1
  have C : ∀ (hl : lenX ≠ 0) (he : errX = 0),
      GzrdReadLoopCore prog gEnv m0 os0
        { regs := gzrdReadRegs gw.gzBid (.ptr bb boff) len (.int .u64 0) (.int .i32 0),
          stack := [("n", bid, .int .u32)], mem := m2, os := os2 }
        { regs := gzrdReadRegs gw.gzBid (.ptr bb boffX) lenX (.int .u64 gotX) (.int .i32 0),
          stack := [("n", bid, .int .u32)], mem := mX, os := osX } := fun hl he =>
    ⟨gw2, bb, boff, len, bid, by rw [hgz2], rfl, hst2, gwX, gotX, lenX, boffX, by rw [hgz2], rfl, (HN hl he).1⟩
  have B : vcExprR prog zlibPointerConfig contracts gEnv
      { regs := gzrdReadRegs gw.gzBid (.ptr bb boffX) lenX (.int .u64 gotX) (.int .i32 errX),
        stack := [("n", bid, .int .u32)], mem := mX, os := osX } [] [] gzrdReadCond fun vc _ s3 _ _ =>
      vcBranch vc
        (if strict then gzrdReadMeas prog s3 < n ∧ gzrdReadInv strict prog gEnv m0 os0
            { regs := gzrdReadRegs gw.gzBid (.ptr bb boff) len (.int .u64 0) (.int .i32 0),
              stack := [("n", bid, .int .u32)], mem := m2, os := os2 } (gzrdReadMeas prog s3) s3
          else gzrdReadInv strict prog gEnv m0 os0
            { regs := gzrdReadRegs gw.gzBid (.ptr bb boff) len (.int .u64 0) (.int .i32 0),
              stack := [("n", bid, .int .u32)], mem := m2, os := os2 } 0 s3)
        (vcStmtListGen strict prog zlibPointerConfig contracts gEnv gzrdLenTy
          (gzrdKBlk5 (fnEntryPost gzreadTU_fn_gz_read (FrozenGzReadPostCohSH prog gEnv m0 os0) m os
            [.ptr gw.gzBid 0, .ptr bb boff, .int .u64 len])) s3 gzrdReadTail) := by
    refine gzrd_readCond (fun hl he => ?_) (fun hq => HX m os gw bb boff len bid mA m2 os2 gw2 E gwX gotX lenX boffX errX
      mX osX (HF hq))
    cases strict
    · exact C hl he
    · exact ⟨(HN hl he).2 rfl, C hl he, rfl⟩
  exact ⟨B, B⟩

end Zlib.Proof.GzreadRd

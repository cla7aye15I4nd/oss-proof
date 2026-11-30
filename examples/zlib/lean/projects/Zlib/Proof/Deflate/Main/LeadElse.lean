import Zlib.Proof.Deflate.Main.Pending
import Zlib.Proof.Deflate.Init.EndSafe

/-!
# `deflate()` segment 2b-else (`Zlib.Proof.DeflateMainLeadElse`): the `Z_BUF_ERROR` check when nothing is pending
-/

namespace Zlib.Proof

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate

set_option maxRecDepth 200000
set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false

local macro "vc_steps" : tactic => `(tactic| (
  vc_unfold_to_loop
  try simp only [forall_eq, eq_self, true_and, and_true]
  vc_unfold_to_loop
  try simp only [forall_eq, eq_self, true_and, and_true]
  vc_unfold_to_loop
  try simp only [forall_eq, eq_self, true_and, and_true]
  vc_unfold_to_loop
  try simp only [forall_eq, eq_self, true_and, and_true]))

/-- Named hypothesis (narrowed `DMLeadElse`): the `RANK(flush) <= RANK(old_flush) && flush != Z_FINISH`
test and its `ERR_RETURN(strm, Z_BUF_ERROR)`, only when `avail_in == 0`. -/
def DMLeadRank {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (B : DeflateBlockFns prog gEnv m0 os0 userExt) : Prop :=
  ∀ (m mc m3 : Mem) (os : OSState) (sb : BlockId) (soff : Int64) (flush : BitVec IntKind.i32.bits)
    (st : BlockId) (lf : Int),
    DeflatePre prog gEnv m0 os0 m os [.ptr sb soff, .int .i32 flush] →
    DMExtra prog gEnv m0 m [.ptr sb soff, .int .i32 flush] →
    0 ≤ flush.toInt → flush.toInt ≤ 5 →
    MemBlocksUnchanged m mc → LibGlobalsOk prog gEnv m0 os0 mc os →
    readField? prog.tags m (.ptr sb soff) "z_stream_s" "state" = some (.ptr st 0) →
    readField? prog.tags m (.ptr sb soff) "z_stream_s" "next_out" ≠ some .null →
    readNatField? prog.tags m (.ptr sb soff) "z_stream_s" "avail_out" ≠ some 0 →
    readIntField? prog.tags m (.ptr st 0) "internal_state" "last_flush" = some lf →
    MemMutRange mc m3 st 76 80 →
    readField? prog.tags m3 (.ptr st 0) "internal_state" "last_flush" = some (.int .i32 flush) →
    ∀ dw, dw.stBid = st → DeflateStateInv prog.tags gEnv m (.ptr sb soff) dw →
    DeflateStateInv prog.tags gEnv m3 (.ptr sb soff) dw →
    readNatField? prog.tags m3 (.ptr st 0) "internal_state" "pending" = some 0 →
    readNatField? prog.tags m (.ptr sb soff) "z_stream_s" "avail_in" = some 0 →
    vcStmtGen true prog zlibPointerConfig (deflateMainSpecs h userExt B).toContracts gEnv (.int .i32)
      (kJoinOf (dmKBCL prog gEnv m0 os0 m3 os [.ptr sb soff, .int .i32 flush] lf) (fun s' => ∃ m4, DM4St prog gEnv m0 os0 m3 m4 os sb soff st flush lf ∧
        s' = { regs := dmRegs3 sb soff flush st (BitVec.ofInt IntKind.i32.bits lf), stack := [], mem := m4, os := os }))
      { regs := dmRegs3 sb soff flush st (BitVec.ofInt IntKind.i32.bits lf), stack := [], mem := m3, os := os } dmLeadElse

theorem dmLeadElse_of {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (B : DeflateBlockFns prog gEnv m0 os0 userExt) (hrank : DMLeadRank h userExt B) : DMLeadElse h userExt B := by
  intro m mc m3 os sb soff flush st lf hpre hx f1 f2 hmu hlibc hst hno hao hlf hmut hrd dw hdw hinv hinv3 hp0
  by_cases hai : readNatField? prog.tags m (.ptr sb soff) "z_stream_s" "avail_in" = some 0
  · exact hrank m mc m3 os sb soff flush st lf hpre hx f1 f2 hmu hlibc hst hno hao hlf hmut hrd dw hdw hinv hinv3 hp0 hai
  dsimp only [dmLeadElse, dmLeadIf, dmStmts, deflateMainAnn, deflateTU_fn_deflate, annotateCStmt, annotateCStmtAux,
    annotateCStmtListAux, List.append_eq, List.cons_append, List.nil_append]
  simp only [List.drop, List.contains_nil, Bool.false_eq_true, ↓reduceIte, dmRegs3]
  rw [vcStmtGen_ifStmt_none_mk]
  vc_steps
  have hok_s := zStreamLayoutOK_of_init h
  have hpre0 := hpre
  obtain ⟨_, sp, fl, hargs, hstx⟩ := hpre
  injection hargs with e1 _
  rcases hstx with hbad | ⟨sb', soff', dw0, nI, nO, aI, aO, owned, hd, hpt, htc, hinv0, _, _, _, _, _, _,
    _, hsbo, hfr, _, _, _, hai0, _, _, _, _, _⟩
  · subst hbad; cases e1
  subst hpt; injection e1 with e1 e2; subst e1 e2
  have hdw0 := deflateStateInv_unique_de hinv0 hinv; subst hdw0
  have hsbne : sb ≠ st := fun e => hsbo (by rw [e, ← hdw]; simp [DeflateWitness.ownedList])
  have hS : m3.blocks sb = m.blocks sb := (hmut.2.1 sb hsbne).trans (hmu.2 sb)
  obtain ⟨hlt, _⟩ := readVal_u32_of_readNatField?_schema hok_s rfl (by deflate_schema_field_tac) rfl hai0
  have rAI : readField? prog.tags m3 (.ptr sb soff) "z_stream_s" "avail_in" =
      some (.int .u32 (BitVec.ofNat 32 aI)) :=
    (readField?_congr_block _ hS).trans (dm_rf_u32 hok_s rfl (by deflate_schema_field_tac) rfl hai0)
  apply vcExprR_arrow_readField?_schema (x := "strm") (stTag := "z_stream_s") (fld := "avail_in") (b := sb)
    (off := soff) (pty := CTy.typedef "z_streamp" (CTy.typedef "z_stream" (CTy.structTy "z_stream_s")).ptr)
    (sty := CTy.typedef "z_stream" (CTy.structTy "z_stream_s")) (mv := []) hok_s rfl
  · exact rAI
  rw [vcExprR_lit_mk]
  refine dm_eq0 hlt ?_
  by_cases hz : aI = 0
  · subst hz; exact absurd hai0 hai
  · simp only [hz, ↓reduceIte, vcBranch, vcTruthy, dm_zero', not_true_eq_false, false_implies, true_and,
      not_false_eq_true, true_implies]
    try dsimp only [kJoinOf]
    refine ⟨m3, Or.inl ⟨rfl, hp0, fun h0 _ _ => hai ((readNatField?_congr_block _ hS).symm.trans h0)⟩, ?_⟩
    simp [SymState.exitBlock, freeStack_nil, dmRegs3]

end Zlib.Proof

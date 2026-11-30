import Zlib.Proof.Deflate.Main.Mid

/-!
# `deflate()` segment 4 (`Zlib.Proof.DeflateMainDispatch`): the dispatch condition
`strm->avail_in != 0 || s->lookahead != 0 || (flush != Z_NO_FLUSH && s->status != FINISH_STATE)`, and the
skip branch (`DMDispPre → DMTrlPre` with no change).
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

def dmDispThen : AnnStmt := match dmDispStmts.headD (.block []) with | .ifStmt _ t _ => t | x => x

/-- Named hypothesis: the dispatch body (block-function call and `bstate` handling), entered with the
condition true. -/
def DMDispBody {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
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
    ∀ mm, DMDispPre prog gEnv m0 os0 m3 mm os sb soff flush dw lf →
    (readNatField? prog.tags mm (.ptr sb soff) "z_stream_s" "avail_in" ≠ some 0 ∨
      readNatField? prog.tags mm (.ptr dw.stBid 0) "internal_state" "lookahead" ≠ some 0 ∨
      (flush.toInt ≠ 0 ∧ readIntField? prog.tags mm (.ptr dw.stBid 0) "internal_state" "status" ≠ some 666)) →
    vcStmtGen true prog zlibPointerConfig (deflateMainSpecs h userExt B).toContracts gEnv (.int .i32)
      { (dmKBCL prog gEnv m0 os0 m3 os [.ptr sb soff, .int .i32 flush] lf) with normal := fun s' => ∃ mm', DMTrlPre prog gEnv m0 os0 m3 mm' os sb soff flush dw lf ∧ s' = dmS sb soff flush st lf mm' os }
      (dmS sb soff flush st lf mm os) dmDispThen

theorem dm_trl_of_skip {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {m3 mm : Mem} {os : OSState}
    {sb : BlockId} {soff : Int64} {flush : BitVec IntKind.i32.bits} {dw : DeflateWitness} {lf : Int}
    (hd : DMDispPre prog gEnv m0 os0 m3 mm os sb soff flush dw lf)
    (hai0 : readNatField? prog.tags mm (.ptr sb soff) "z_stream_s" "avail_in" = some 0)
    (hcf : flush.toInt = 0 ∨ readIntField? prog.tags mm (.ptr dw.stBid 0) "internal_state" "status" = some 666)
    (f0 : 0 ≤ flush.toInt)
    (hlf3 : ∀ dw', DeflateStateInv prog.tags gEnv m3 (.ptr sb soff) dw' →
      readIntField? prog.tags m3 (.ptr dw'.stBid 0) "internal_state" "last_flush" = some flush.toInt) :
    DMTrlPre prog gEnv m0 os0 m3 mm os sb soff flush dw lf := by
  refine ⟨DMMid.toL f0 hlf3 hd.1, hd.2.1, fun h4 => ?_, fun aI aI' aO aO' w ha1 ha2 _ _ _ _ _ hf4 hpos hs3 => ?_,
    fun aI' aO' h1 _ _ => ?_, fun aO' p' _ _ h3 => ?_, fun _ => hd.2.2.1, fun _ => hd.2.2.2.1, hd.1.2.2.2.2.2.2.2.2.1⟩
  · rcases hcf with h0 | h6
    · omega
    · exact h6
  · rcases hcf with h0 | h6
    · rcases hpos with hpos | hpos
      · left; rw [hai0] at ha2; injection ha2 with e; omega
      · exact absurd h0 hpos
    · rcases hs3 with hs3 | hs3
      · exact absurd (hd.1.2.2.2.2.2.2.1 h6) hs3
      · left; rw [hai0] at ha2; injection ha2 with e; omega
  · rw [hai0] at h1; injection h1 with e; exact e.symm
  · rw [hd.2.2.1] at h3; injection h3 with e; exact e.symm

theorem dmDispatch_of {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (B : DeflateBlockFns prog gEnv m0 os0 userExt) (hb : DMDispBody h userExt B) : DMDispatch h userExt B := by
  intro m mc m3 os sb soff flush st lf hpre hx f1 f2 hmu hlibc hst hno hao hlf hmut hrd dw hdw hinv hinv3 mm hd
  have hb' := hb m mc m3 os sb soff flush st lf hpre hx f1 f2 hmu hlibc hst hno hao hlf hmut hrd dw hdw hinv hinv3 mm hd
  subst hdw
  have hlf3d : ∀ dw', DeflateStateInv prog.tags gEnv m3 (.ptr sb soff) dw' →
      readIntField? prog.tags m3 (.ptr dw'.stBid 0) "internal_state" "last_flush" = some flush.toInt :=
    fun dw' hi => by
      have e := deflateStateInv_unique_de hinv3 hi; subst e; unfold readIntField?; rw [hrd]; simp
  have hsplit : dmDispStmts = [.ifStmt (match dmDispStmts.headD (.block []) with | .ifStmt c _ _ => c | _ => .lit 0)
      dmDispThen none] := by rfl
  rw [hsplit]
  dsimp only [dmS]
  rw [vcStmtListGen_singleton_mk, vcStmtGen_ifStmt_none_mk]
  dsimp only [dmDispStmts, dmStmts, deflateMainAnn, deflateTU_fn_deflate, annotateCStmt, annotateCStmtAux,
    annotateCStmtListAux, List.append_eq, List.cons_append, List.nil_append]
  simp only [List.drop, List.take, List.headD, List.contains_nil, Bool.false_eq_true, ↓reduceIte, dmRegs3]
  vc_steps
  have hok_s := zStreamLayoutOK_of_init h
  have hok_d := internalStateLayoutOK_of_init h
  have hinvm := hd.1.2.2.1
  obtain ⟨⟨_, _, sp, fl, r, hargs, _, hor⟩, _⟩ := hd.1.1
  injection hargs with e1 _
  rcases hor with ⟨hbad, _⟩ | ⟨sb', soff', dw', _, _, _, _, aI, aI', aO, aO', _, _, hpt, _, _, _, _, _, _, _, _,
    hai, _, hao, _, hai', _, hao', _⟩
  · rw [hbad] at e1; cases e1
  subst e1; injection hpt with e2 e3; subst e2 e3
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hpos⟩ := hinvm.1.2.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hlk, _⟩ := hpos
  obtain ⟨sv, hsv, hsvm⟩ := hinvm.1.2.2.2.2.2.2.2.2.1
  obtain ⟨hai32, _⟩ := readVal_u32_of_readNatField?_schema hok_s rfl (by deflate_schema_field_tac) rfl hai'
  have rAI : readField? prog.tags mm (.ptr sb soff) "z_stream_s" "avail_in" = some (.int .u32 (BitVec.ofNat 32 aI')) :=
    dm_rf_u32 hok_s rfl (by deflate_schema_field_tac) rfl hai'
  apply vcExprR_arrow_readField?_schema (x := "strm") (stTag := "z_stream_s") (fld := "avail_in") (b := sb)
    (off := soff) (pty := CTy.typedef "z_streamp" (CTy.typedef "z_stream" (CTy.structTy "z_stream_s")).ptr)
    (sty := CTy.typedef "z_stream" (CTy.structTy "z_stream_s")) (mv := []) hok_s rfl
  · exact rAI
  rw [vcExprR_lit_mk]
  refine dm_ne0 hai32 ?_
  by_cases hz : aI' = 0
  · subst hz
    simp only [↓reduceIte, vcBranch, vcTruthy, dm_zero', not_true_eq_false, false_implies, true_and,
      not_false_eq_true, true_implies]
    vc_steps
    obtain ⟨look, hlk'⟩ : ∃ l, readNatField? prog.tags mm (.ptr dw.stBid 0) "internal_state" "lookahead" = some l :=
      ⟨_, hlk⟩
    obtain ⟨hlk32, _⟩ := readVal_u32_of_readNatField?_schema hok_d rfl (by deflate_schema_field_tac) rfl hlk'
    have rLK : readField? prog.tags mm (.ptr dw.stBid 0) "internal_state" "lookahead" =
        some (.int .u32 (BitVec.ofNat 32 look)) := dm_rf_u32 hok_d rfl (by deflate_schema_field_tac) rfl hlk'
    apply vcExprR_arrow_readField?_schema (x := "s") (stTag := "internal_state") (fld := "lookahead")
      (b := dw.stBid) (off := 0) (pty := (CTy.typedef "deflate_state" (CTy.structTy "internal_state")).ptr)
      (sty := CTy.typedef "deflate_state" (CTy.structTy "internal_state")) (mv := []) hok_d rfl
    · exact rLK
    rw [vcExprR_lit_mk]
    refine dm_ne0 hlk32 ?_
    by_cases hz2 : look = 0
    · subst hz2
      simp only [↓reduceIte, vcBranch, vcTruthy, dm_zero', not_true_eq_false, false_implies, true_and, not_false_eq_true, true_implies]
      vc_steps
      by_cases hf : flush.toInt = 0
      · simp only [hf, bne_self_eq_false, Bool.false_eq_true, decide_false, ↓reduceIte, vcBranch, vcTruthy, dm_zero',
          not_true_eq_false, false_implies, true_and, not_false_eq_true, true_implies]
        first
          | exact ⟨mm, dm_trl_of_skip hd hai' (Or.inl hf) f1 hlf3d, rfl⟩
          | (vc_steps; exact ⟨mm, dm_trl_of_skip hd hai' (Or.inl hf) f1 hlf3d, rfl⟩)
      · have hf' := hf
        simp only [bne_iff_ne, ne_eq, hf, not_false_eq_true, decide_true, ↓reduceIte, vcBranch, vcTruthy, dm_one',
          not_true_eq_false, false_implies, and_true, true_implies]
        vc_steps
        have rST : readField? prog.tags mm (.ptr dw.stBid 0) "internal_state" "status" =
            some (.int .i32 (BitVec.ofInt IntKind.i32.bits sv)) :=
          dm_rf_i32 hok_d rfl (by deflate_schema_field_tac) rfl hsv
        apply vcExprR_arrow_readField?_schema (x := "s") (stTag := "internal_state") (fld := "status")
          (b := dw.stBid) (off := 0) (pty := (CTy.typedef "deflate_state" (CTy.structTy "internal_state")).ptr)
          (sty := CTy.typedef "deflate_state" (CTy.structTy "internal_state")) (mv := []) hok_d rfl
        · exact rST
        rw [vcExprR_lit_mk]
        refine dm_nei ?_
        have hs66 : (BitVec.ofInt IntKind.i32.bits sv).toInt = (BitVec.ofInt IntKind.i32.bits 666).toInt ↔ sv = 666 := by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hsvm
          rcases hsvm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
        by_cases hs6 : (BitVec.ofInt IntKind.i32.bits sv).toInt = (BitVec.ofInt IntKind.i32.bits 666).toInt
        · simp only [hs6, ↓reduceIte, vcBranch, vcTruthy, dm_zero', not_true_eq_false, false_implies, true_and, not_false_eq_true, true_implies]
          have e6 := hs66.mp hs6; subst e6
          first
            | exact ⟨mm, dm_trl_of_skip hd hai' (Or.inr hsv) f1 hlf3d, rfl⟩
            | (vc_steps; exact ⟨mm, dm_trl_of_skip hd hai' (Or.inr hsv) f1 hlf3d, rfl⟩)
        · simp only [hs6, ↓reduceIte, vcBranch, vcTruthy, dm_one', not_true_eq_false, false_implies, and_true, not_false_eq_true, true_implies]
          exact hb' (Or.inr (Or.inr ⟨hf', by rw [hsv]; exact fun e => hs6 (hs66.mpr (Option.some.inj e))⟩))
    · simp only [hz2, ↓reduceIte, vcBranch, vcTruthy, dm_one', not_true_eq_false, false_implies, and_true, not_false_eq_true, true_implies]
      exact hb' (Or.inr (Or.inl (by rw [hlk']; exact fun e => hz2 (Option.some.inj e))))
  · simp only [hz, ↓reduceIte, vcBranch, vcTruthy, dm_one', not_true_eq_false, false_implies, and_true,
      not_false_eq_true, true_implies]
    exact hb' (Or.inl (by rw [hai']; exact fun e => hz (Option.some.inj e)))

end Zlib.Proof

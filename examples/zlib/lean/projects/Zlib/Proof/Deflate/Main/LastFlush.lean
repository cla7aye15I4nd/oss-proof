import Zlib.Proof.Deflate.Main.Entry2
import Zlib.Proof.Inffast.Ctx

/-!
# `deflate()` segment 2a (`Zlib.Proof.DeflateMainLastFlush`):
`old_flush = s->last_flush; s->last_flush = flush;`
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

/-- Registers after `old_flush = s->last_flush`. -/
def dmRegs3 (sb : BlockId) (soff : Int64) (flush : BitVec IntKind.i32.bits) (st : BlockId)
    (lf : BitVec IntKind.i32.bits) : RegEnv :=
  [("s", Val.ptr st 0, (CTy.typedef "deflate_state" (CTy.structTy "internal_state")).ptr),
   ("old_flush", Val.int IntKind.i32 lf, CTy.int IntKind.i32),
   ("flush", Val.int IntKind.i32 flush, CTy.int IntKind.i32),
   ("strm", Val.ptr sb soff, CTy.typedef "z_streamp" (CTy.typedef "z_stream" (CTy.structTy "z_stream_s")).ptr)]

/-- Named hypothesis (segments 2b–5): the body after `s->last_flush = flush`. The new memory `m3`
differs from `mc` only in the 4 bytes of `last_flush` (offset 76), which now reads `flush`. -/
def DM3Tail {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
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
    vcStmtListGen true prog zlibPointerConfig (deflateMainSpecs h userExt B).toContracts gEnv (.int .i32)
      (dmKBC prog gEnv m0 os0 m os [.ptr sb soff, .int .i32 flush])
      { regs := dmRegs3 sb soff flush st (BitVec.ofInt IntKind.i32.bits lf), stack := [], mem := m3, os := os }
      (dmStmts.drop 8)

theorem dm2Tail_of {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (B : DeflateBlockFns prog gEnv m0 os0 userExt) (ht : DM3Tail h userExt B) : DM2Tail h userExt B := by
  intro m mc os sb soff flush st hpre hx f1 f2 hmu hlibc hst hno hao
  have hpre0 := hpre
  obtain ⟨_, sp, fl, hargs, hstx⟩ := hpre
  injection hargs with e1 _
  rcases hstx with hbad | ⟨sb', soff', dw, nI, nO, aI, aO, owned, hd, hpt, htc, hinv, _⟩
  · subst hbad; cases e1
  subst hpt; injection e1 with e1 e2; subst e1 e2
  have est : dw.stBid = st := by
    have := hinv.1.2.2.1; rw [hst] at this; injection this with this; injection this with this; exact this.symm
  subst est
  have hok_d := internalStateLayoutOK_of_init h
  have hT := hmu.2 dw.stBid
  obtain ⟨_, _, lf0, _, _, _, _, _, hlf, _⟩ := hinv.1.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨hlo, hhi, hrvlf⟩ := readVal_i32_of_readIntField?_schema hok_d rfl (by deflate_schema_field_tac) rfl hlf
  have rLF : readField? prog.tags mc (.ptr dw.stBid 0) "internal_state" "last_flush" =
      some (.int .i32 (BitVec.ofInt IntKind.i32.bits lf0)) :=
    (readField?_congr_block _ hT).trans (dm_rf_i32 hok_d rfl (by deflate_schema_field_tac) rfl hlf)
  have hsa : StructAt prog.tags mc dw.stBid 0 internalStateSchema true FieldVals.empty := by
    obtain ⟨blk, hb, hk, hp, hsz, hal⟩ := hinv.1.2.1
    refine HeapRwBlock.to_structAt_of_aligned hok_d ⟨blk, hT.trans hb, hk, hp, by exact hsz, by exact hal⟩ ?_
    intro blk' hb'
    have rStrm : readField? prog.tags mc (.ptr dw.stBid 0) "internal_state" "strm" = some (.ptr sb soff) :=
      (readField?_congr_block _ hT).trans hinv.1.2.2.2.2.2.2.2.1
    have hrs := readVal_of_readField?_schema hok_d rfl (by deflate_schema_field_tac) rStrm
    have h0 : Int64.ofInt ((0 : Int64).toInt + ((0 : Nat) : Int)) = 0 := by decide
    rw [h0] at hrs
    exact isAligned_8_of_readVal_ptr (tags := prog.tags) (el := CTy.typedef "z_stream" (CTy.structTy "z_stream_s")) hb' hrs
  rw [(List.take_append_drop 2 (dmStmts.drop 6)).symm]
  refine vcStmtListGen_append (J := fun s' => ∃ m3, MemMutRange mc m3 dw.stBid 76 80 ∧
      readField? prog.tags m3 (.ptr dw.stBid 0) "internal_state" "last_flush" = some (.int .i32 flush) ∧
      s' = { regs := dmRegs3 sb soff flush dw.stBid (BitVec.ofInt IntKind.i32.bits lf0),
             stack := [], mem := m3, os := os })
    (fun _ => rfl) (fun _ => rfl) ?_ ?_
  rotate_left
  · rintro s' ⟨m3, hmut, hrd, rfl⟩
    simp only [List.drop_drop, Nat.reduceAdd]
    exact ht m mc m3 os sb soff flush dw.stBid lf0 hpre0 hx f1 f2 hmu hlibc hst hno hao hlf hmut hrd
  dsimp only [dmStmts, deflateMainAnn, deflateTU_fn_deflate, annotateCStmt, annotateCStmtAux,
    annotateCStmtListAux, List.append_eq, List.cons_append, List.nil_append]
  simp only [dmRegs2, List.drop, List.take, List.contains_nil, Bool.false_eq_true, ↓reduceIte]
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
  vc_steps
  apply vcExprR_arrow_readField?_schema (x := "s") (stTag := "internal_state") (fld := "last_flush")
    (b := dw.stBid) (off := 0) (pty := (CTy.typedef "deflate_state" (CTy.structTy "internal_state")).ptr)
    (sty := CTy.typedef "deflate_state" (CTy.structTy "internal_state")) (mv := []) hok_d rfl
  · exact rLF
  vc_steps
  refine ⟨⟨_, rfl⟩, ?_⟩
  apply sh1_vcExprDiscard_assign_arrow hsa
  focus reg_lookup_tac
  focus decide
  focus str_not_mem_tac
  focus rfl
  focus rfl
  focus deflate_schema_field_tac
  focus decide
  rw [vcExprR_var_mk]
  simp only [RegEnv.lookup_cons, string_beq_eq_decide, String.reduceEq,
     decide_true, decide_false, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
  rw [vcVarCont_some]
  refine ⟨by decide, List.not_mem_nil, Val.noConfusion, ?_⟩
  refine StructAt.vc_write_match_at (fd := ⟨"last_flush", 76, .int .i32, 4, 4⟩) (fld := "last_flush") hsa
    (by deflate_schema_field_tac) rfl (by decide) (fun _ hp => by cases hp) ?_
  refine vcCast_of_pure (rv := .int .i32 flush)
    (by simp [vcPureCast?, CTy.unqual, CTy.isVoid, CTy.intKind?, Sem.ofIntCast, IntKind.signed, valIntNum]) ?_
  refine ⟨⟨_, rfl⟩, fun m3 _ hs3 hmut => ⟨m3, ?_, ?_, ?_⟩⟩
  · have h0 : (0 : Int64).toInt.toNat = 0 := by decide
    simpa only [h0, Nat.zero_add] using hmut
  · exact structAt_readField?_eq hs3 rfl (by deflate_schema_field_tac) (FieldVals.set_self _ _ _)
  · simp only [dmRegs3]

end Zlib.Proof

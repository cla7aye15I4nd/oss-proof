import Zlib.Proof.Deflate.Main.Trl.W2

/-!
# `deflate()` trailer — `flush_pending(strm); if (s->wrap > 0) s->wrap = -s->wrap;
return s->pending != 0 ? Z_OK : Z_STREAM_END;` (`Zlib.Proof.DeflateMainTrlRest`)

The VC of the last three statements, down to the pure obligation `DMTrlFin` (the `flush_pending`
precondition after the trailer bytes and the final post).
-/

namespace Zlib.Proof.DeflateMainTrl

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate Zlib.Proof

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

theorem dmt_gti {cfg : PointerConfig} {tags : TypeEnv} {m : Mem} {a b : BitVec IntKind.i32.bits}
    {K : Val → CTy → Prop}
    (hk : K (.int .i32 (if a.toInt > b.toInt then 1 else 0)) (.int .i32)) :
    vcBinary cfg tags m .gt (.int .i32 a) (.int .i32) (.int .i32 b) (.int .i32) K := by
  unfold vcBinary vcIntBinOp
  simp only [CTy.intKind?]
  refine ⟨trivial, ?_⟩
  have e : IntKind.usualArith .i32 .i32 = .i32 := rfl
  by_cases hab : a.toInt > b.toInt
  · simp only [hab, ↓reduceIte] at hk; simpa [e, valIntNum, IntKind.signed, Sem.cmpOrd, BitVec.ofInt_toInt, hab] using hk
  · simp only [hab, ↓reduceIte] at hk; simpa [e, valIntNum, IntKind.signed, Sem.cmpOrd, BitVec.ofInt_toInt, hab] using hk

theorem dmt_wrap_rf {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) {mc m3 : Mem} {os : OSState} {st : BlockId} {stblk : Block}
    (hmut : MemMutRange mc m3 st 48 52) (hstc : mc.blocks st = some stblk) (hne : st ≠ os.errnoBlk) :
    ∀ fld, fld ≠ "wrap" → readField? prog.tags m3 (.ptr st 0) "internal_state" fld =
      readField? prog.tags mc (.ptr st 0) "internal_state" fld := by
  have hok := internalStateLayoutOK_of_init h
  have hcomp := internalStateSchemaComplete_of_init h
  intro fld hfld
  unfold readField?
  cases hfl : fieldLayout? prog.tags (.structTy "internal_state") fld with
  | none => rfl
  | some p =>
    obtain ⟨foff, fty⟩ := p
    simp only [bind, Option.bind]
    obtain ⟨fd, hmem, hname, hoff, hty⟩ := hcomp fld foff fty hfl
    have hlf_mem := (StructSchema.field?_mem (fld := "wrap") (s := internalStateSchema)
      (fd := ⟨"wrap", 48, .int .i32, 4, 4⟩) (by deflate_schema_field_tac)).1
    have hdisj := hok.pairwise_disjoint hmem hlf_mem (by rw [hname]; exact hfld)
    have hsz := (hok.fieldSizesAligns fd hmem).1
    have hlt := (hok.fieldMeta hmem).2.1
    have hsize : internalStateSchema.size = 5968 := rfl
    subst hoff hty
    refine GzlibCore.readVal_eq_of_memMutRange hmut hstc hne (d7_off_nonneg _ (by omega)) ?_
    rw [d7_off _ (by omega), hsz]
    dsimp only at hdisj
    omega

/-- Named hypothesis (pure): the `flush_pending` precondition after the trailer bytes, `wrap` unchanged, and
the final post. -/
def DMTrlFin (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) : Prop :=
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
    ∀ mm, DMTrlPreC prog gEnv m0 os0 m3 mm os sb soff flush dw lf → flush.toInt = 4 →
    ∀ w, readIntField? prog.tags mm (.ptr st 0) "internal_state" "wrap" = some w → 0 < w →
    ∀ m7, DMTrlEmit prog gEnv m0 os0 mm m7 os sb soff dw w →
    FlushPendingPre prog gEnv m0 os0 m7 os [.ptr sb soff] ∧
    DeflateStateInv prog.tags gEnv m7 (.ptr sb soff) dw ∧
    readIntField? prog.tags m7 (.ptr st 0) "internal_state" "wrap" = some w ∧
    ∀ m8, FrozenFlushPendingPost prog gEnv m0 os0 m7 os [.ptr sb soff] .void m8 os →
    ∀ m9, MemMutRange m8 m9 st 48 52 →
    readField? prog.tags m9 (.ptr st 0) "internal_state" "wrap" = some (.int .i32 (BitVec.ofInt IntKind.i32.bits (-w))) →
    ∀ p9, readNatField? prog.tags m9 (.ptr st 0) "internal_state" "pending" = some p9 →
    DeflatePostWFCL prog gEnv m0 os0 lf m3 os [.ptr sb soff, .int .i32 flush]
      (.int .i32 (if p9 = 0 then 1 else 0)) m9 os

theorem dmTrlRest_of {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (B : DeflateBlockFns prog gEnv m0 os0 userExt) (hfin : DMTrlFin prog gEnv m0 os0) :
    DMTrlRest h userExt B := by
  intro m mc m3 os sb soff flush st lf hpre hx f1 f2 hmu hlibc hst hno hao hlf hmut hrd dw hdw hinv hinv3 mm hd hf4
    w hwm hwp m7 hem
  obtain ⟨hfpre, hinv7, hw7, hpost⟩ := hfin m mc m3 os sb soff flush st lf hpre hx f1 f2 hmu hlibc hst hno hao hlf hmut hrd
    dw hdw hinv hinv3 mm hd hf4 w hwm hwp m7 hem
  subst hdw
  have hok_d := internalStateLayoutOK_of_init h
  have hok_s := zStreamLayoutOK_of_init h
  let fp := flushPendingSpec h userExt
  dsimp only [dmS, dmTrlStmts, dmStmts, deflateMainAnn, deflateTU_fn_deflate, annotateCStmt, annotateCStmtAux,
    annotateCStmtListAux, List.append_eq, List.cons_append, List.nil_append]
  simp only [List.drop, List.contains_nil, Bool.false_eq_true, ↓reduceIte, dmRegs3]
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
  vc_steps
  rw [h.base.gEnv_lookup_none "flush_pending" (by decide)]
  try rw [(show Sem.enumConst? prog.tags "flush_pending" = none by
    rw [h.prog_tags_eq]; exact enumConst_none_of_not_mem (by decide))]
  try rw [h.prog_fnProtos_flush_pending]
  try dsimp only
  try dsimp only [CTy.unqual]
  try change match (deflateMainSpecs h userExt B).toContracts "flush_pending" with
    | none => False | some spec => _
  rw [dm_ctr_fp h userExt B]; dsimp only [CallSpec.toCallContract]
  refine ⟨fp.sym_eq, fp.retTy_eq.symm, by rw [fp.paramTys_eq]; rfl, fp.variadic_eq.symm, ?_⟩
  vc_steps
  have hco : coerceCallArgs m7 fp.spec.paramTys fp.spec.variadic
      [(.ptr sb soff, (CTy.typedef "z_stream" (CTy.structTy "z_stream_s")).ptr)] = some [.ptr sb soff] := by
    rw [fp.paramTys_eq, fp.variadic_eq]; exact coerceCallArgs_singleton_scalar (Or.inr ⟨sb, soff, rfl⟩)
  rw [hco]; dsimp only; rw [fp.pre_eq]
  refine ⟨hfpre, fun rv m8 os8 hpo => ?_⟩
  rw [fp.post_eq] at hpo
  have hpo0 := hpo
  obtain ⟨⟨hrv, hos8, _, sp2, sb2, soff2, dw2, _, _, _, _, _, pend', _, _, hargs2, hpt2, hinvA, hinv8, _, _, hstf, _,
    _, _, _, _, hpd8, _⟩, _⟩ := hpo
  subst hrv; subst os8
  injection hargs2 with e3 _; subst e3; injection hpt2 with e4 e5; subst e4 e5
  have e6 := deflateStateInv_unique_de hinv7 hinvA; subst e6
  vc_steps
  have hw8 : readIntField? prog.tags m8 (.ptr dw.stBid 0) "internal_state" "wrap" = some w := by
    unfold readIntField? at hw7 ⊢; rw [hstf "wrap" (by decide)]; exact hw7
  have rW8 : readField? prog.tags m8 (.ptr dw.stBid 0) "internal_state" "wrap" =
      some (.int .i32 (BitVec.ofInt IntKind.i32.bits w)) := dm_rf_i32 hok_d rfl (by deflate_schema_field_tac) rfl hw8
  obtain ⟨w', hw', hwr1, hwr2⟩ := hinv8.1.2.2.2.2.2.2.2.2.2.1
  have ew : w' = w := by rw [hw8] at hw'; exact (Option.some.inj hw').symm
  subst ew
  have hwt : (BitVec.ofInt IntKind.i32.bits w').toInt = w' := by
    obtain rfl | rfl | rfl | rfl | rfl : w' = -2 ∨ w' = -1 ∨ w' = 0 ∨ w' = 1 ∨ w' = 2 := by omega
    all_goals decide
  have h0 : (BitVec.ofInt IntKind.i32.bits 0).toInt = 0 := by decide
  apply vcExprR_arrow_readField?_schema (x := "s") (stTag := "internal_state") (fld := "wrap")
    (b := dw.stBid) (off := 0) (pty := (CTy.typedef "deflate_state" (CTy.structTy "internal_state")).ptr)
    (sty := CTy.typedef "deflate_state" (CTy.structTy "internal_state")) (mv := []) hok_d rfl
  · exact rW8
  rw [vcExprR_lit_mk]
  refine dmt_gti ?_
  simp only [hwt, h0, show w' > 0 from hwp, ↓reduceIte, vcBranch, vcTruthy, dm_one', not_true_eq_false,
    false_implies, and_true, true_implies]
  have hsa : StructAt prog.tags m8 dw.stBid 0 internalStateSchema true FieldVals.empty := by
    obtain ⟨blk, hb, hk, hp, hsz, hal⟩ := hinv8.1.2.1
    refine HeapRwBlock.to_structAt_of_aligned hok_d ⟨blk, hb, hk, hp, by exact hsz, by exact hal⟩ ?_
    intro blk' hb'
    have rStrm : readField? prog.tags m8 (.ptr dw.stBid 0) "internal_state" "strm" = some (.ptr sb soff) :=
      hinv8.1.2.2.2.2.2.2.2.1
    have hrs := readVal_of_readField?_schema hok_d rfl (by deflate_schema_field_tac) rStrm
    have h0 : Int64.ofInt ((0 : Int64).toInt + ((0 : Nat) : Int)) = 0 := by decide
    rw [h0] at hrs
    exact isAligned_8_of_readVal_ptr (tags := prog.tags) (el := CTy.typedef "z_stream" (CTy.structTy "z_stream_s")) hb' hrs
  vc_steps
  apply sh1_vcExprDiscard_assign_arrow hsa
  focus reg_lookup_tac
  focus decide
  focus str_not_mem_tac
  focus rfl
  focus rfl
  focus deflate_schema_field_tac
  focus decide
  vc_steps
  apply vcExprR_arrow_readField?_schema (x := "s") (stTag := "internal_state") (fld := "wrap")
    (b := dw.stBid) (off := 0) (pty := (CTy.typedef "deflate_state" (CTy.structTy "internal_state")).ptr)
    (sty := CTy.typedef "deflate_state" (CTy.structTy "internal_state")) (mv := []) hok_d rfl
  · exact rW8
  vc_steps
  rw [hwt]
  refine ⟨⟨decide_eq_true (by first | (simp [IntKind.minVal, IntKind.bits, IntKind.signed]; omega) | omega),
    decide_eq_true (by first | (simp [IntKind.maxVal, IntKind.bits, IntKind.signed]; omega) | omega)⟩, ?_⟩
  refine StructAt.vc_write_match_at (fd := ⟨"wrap", 48, .int .i32, 4, 4⟩) (fld := "wrap") hsa
    (by deflate_schema_field_tac) rfl (by decide) (fun _ hp => by cases hp) ?_
  refine vcCast_of_pure (rv := .int .i32 (BitVec.ofInt IntKind.i32.bits (-w')))
    (by
      simp [vcPureCast?, CTy.unqual, CTy.isVoid, CTy.intKind?, Sem.ofIntCast, IntKind.signed, valIntNum]
      try (obtain rfl | rfl | rfl | rfl | rfl : w' = -2 ∨ w' = -1 ∨ w' = 0 ∨ w' = 1 ∨ w' = 2 := by omega
           all_goals decide)) ?_
  refine ⟨⟨_, rfl⟩, fun m9 _ hs9 hmut9 => ?_⟩
  have hm9 : MemMutRange m8 m9 dw.stBid 48 52 := by
    have h0 : (0 : Int64).toInt.toNat = 0 := by decide
    simpa only [h0, Nat.zero_add] using hmut9
  have hrd9 : readField? prog.tags m9 (.ptr dw.stBid 0) "internal_state" "wrap" =
      some (.int .i32 (BitVec.ofInt IntKind.i32.bits (-w'))) :=
    structAt_readField?_eq hs9 rfl (by deflate_schema_field_tac) (FieldVals.set_self _ _ _)
  have hne_st : dw.stBid ≠ os.errnoBlk := by
    obtain ⟨hlib0, sp, fl, hargs, hstx⟩ := hpre
    injection hargs with e1 _
    rcases hstx with hbad | ⟨sb', soff', dw0, _, _, _, _, _, _, hpt, _, hinv0, _, _, _, _, _, _, _, _, hfr, _⟩
    · subst hbad; cases e1
    subst hpt; injection e1 with e1 e2; subst e1 e2
    have hdw0 := deflateStateInv_unique_de hinv0 hinv; subst hdw0
    rw [hlibc.2.2.errnoBlkEq]; exact (hfr dw0.stBid (by simp [DeflateWitness.ownedList])).2
  obtain ⟨st8blk, hst8, _⟩ := hinv8.owned_heap dw.stBid (by simp [DeflateWitness.ownedList])
  have hpd9 : readNatField? prog.tags m9 (.ptr dw.stBid 0) "internal_state" "pending" = some pend' := by
    unfold readNatField? at hpd8 ⊢; rw [dmt_wrap_rf h hm9 hst8 hne_st _ (by decide)]; exact hpd8
  obtain ⟨hlt9, _⟩ := readVal_u64_of_readNatField?_dw hok_d rfl (by deflate_schema_field_tac) rfl hpd9
  have rP9 : readField? prog.tags m9 (.ptr dw.stBid 0) "internal_state" "pending" =
      some (.int .u64 (BitVec.ofNat 64 pend')) := dm_rf_u64 hok_d rfl (by deflate_schema_field_tac) rfl hpd9
  vc_steps
  apply vcExprR_arrow_readField?_schema (x := "s") (stTag := "internal_state") (fld := "pending")
    (b := dw.stBid) (off := 0) (pty := (CTy.typedef "deflate_state" (CTy.structTy "internal_state")).ptr)
    (sty := CTy.typedef "deflate_state" (CTy.structTy "internal_state")) (mv := []) hok_d rfl
  · exact rP9
  rw [vcExprR_lit_mk]
  refine dm_ne0_64 hlt9 ?_
  have hP := hpost m8 hpo0 m9 hm9 hrd9 pend' hpd9
  by_cases hz : pend' = 0
  · simp only [hz, ↓reduceIte, vcBranch, vcTruthy, dm_zero', not_true_eq_false, false_implies, true_and,
      not_false_eq_true, true_implies] at hP ⊢
    vc_steps
    have e1 : BitVec.ofInt IntKind.i32.bits 1 = 1 := by decide
    rw [e1]; exact hP
  · simp only [hz, ↓reduceIte, vcBranch, vcTruthy, dm_one', not_true_eq_false, false_implies, and_true,
      not_false_eq_true, true_implies] at hP ⊢
    vc_steps
    exact hP

end Zlib.Proof.DeflateMainTrl

import Zlib.Proof.Deflate.Main.LeadThen

/-!
# `deflate()` segment 2b-ret (`Zlib.Proof.DeflateMainLeadRet`): `{ s->last_flush = -1; return Z_OK; }`
after `flush_pending` filled the output buffer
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

theorem dm_lf_rf0 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) {mc m3 : Mem} {os : OSState} {st : BlockId} {stblk : Block}
    (hmut : MemMutRange mc m3 st 76 80) (hstc : mc.blocks st = some stblk) (hne : st ≠ os.errnoBlk) :
    ∀ fld, fld ≠ "last_flush" → readField? prog.tags m3 (.ptr st 0) "internal_state" fld =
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
    have hlf_mem := (StructSchema.field?_mem (fld := "last_flush") (s := internalStateSchema)
      (fd := ⟨"last_flush", 76, .int .i32, 4, 4⟩) (by deflate_schema_field_tac)).1
    have hdisj := hok.pairwise_disjoint hmem hlf_mem (by rw [hname]; exact hfld)
    have hsz := (hok.fieldSizesAligns fd hmem).1
    have hlt := (hok.fieldMeta hmem).2.1
    have hsize : internalStateSchema.size = 5968 := rfl
    subst hoff hty
    refine GzlibCore.readVal_eq_of_memMutRange hmut hstc hne (d7_off_nonneg _ (by omega)) ?_
    rw [d7_off _ (by omega), hsz]
    dsimp only at hdisj
    omega

/-- Named hypothesis: the post of the `Z_OK` early return (pure memory-level). -/
def DMRetPost (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) : Prop :=
  ∀ (m mc m3 m4 : Mem) (os : OSState) (sb : BlockId) (soff : Int64) (flush : BitVec IntKind.i32.bits)
    (st : BlockId) (lf : Int) (dw : DeflateWitness),
    DeflatePre prog gEnv m0 os0 m os [.ptr sb soff, .int .i32 flush] →
    DMExtra prog gEnv m0 m [.ptr sb soff, .int .i32 flush] →
    0 ≤ flush.toInt → flush.toInt ≤ 5 →
    readNatField? prog.tags m (.ptr sb soff) "z_stream_s" "avail_out" ≠ some 0 →
    MemBlocksUnchanged m mc → LibGlobalsOk prog gEnv m0 os0 mc os → MemMutRange mc m3 st 76 80 →
    readField? prog.tags m3 (.ptr st 0) "internal_state" "last_flush" = some (.int .i32 flush) →
    dw.stBid = st → DeflateStateInv prog.tags gEnv m (.ptr sb soff) dw →
    DeflateStateInv prog.tags gEnv m3 (.ptr sb soff) dw →
    (∃ p, readNatField? prog.tags m3 (.ptr st 0) "internal_state" "pending" = some p ∧ p ≠ 0) →
    (∀ x, x ≠ st → m3.blocks x = m.blocks x) →
    FrozenFlushPendingPost prog gEnv m0 os0 m3 os [.ptr sb soff] .void m4 os →
    readNatField? prog.tags m4 (.ptr sb soff) "z_stream_s" "avail_out" = some 0 →
    ∀ m5, MemMutRange m4 m5 st 76 80 →
    readField? prog.tags m5 (.ptr st 0) "internal_state" "last_flush" = some (.int .i32 (-1)) →
    FrozenDeflatePostC prog gEnv m0 os0 m3 os [.ptr sb soff, .int .i32 flush] (.int .i32 0) m5 os ∧
    DeflateXCL0 prog gEnv m3 [.ptr sb soff, .int .i32 flush] (.int .i32 0) m5 lf

theorem dmLeadRet_of {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (B : DeflateBlockFns prog gEnv m0 os0 userExt) (hpost : DMRetPost prog gEnv m0 os0) :
    DMLeadRet h userExt B := by
  intro m mc m3 m4 os sb soff flush st lf K dw hpre hx f1 f2 hao hmu hlibc hmut hrd hdw hinv hinv3 hpp hob hfp hao4 hK
  have hpost' := hpost m mc m3 m4 os sb soff flush st lf dw hpre hx f1 f2 hao hmu hlibc hmut hrd hdw hinv hinv3 hpp hob
    hfp hao4
  subst hdw
  have hfpE := dm_fp_errno hfp
  have hok_d := internalStateLayoutOK_of_init h
  obtain ⟨⟨_, _, _, sp4, sb4, soff4, dw4, _, _, _, _, _, _, _, _, hargs4, hpt4, hinvA, hinv4, _, _, hfldFP, _⟩, _⟩ := hfp
  injection hargs4 with e1 _; subst e1; injection hpt4 with e1 e2; subst e1 e2
  have hdw4 := deflateStateInv_unique_de hinvA hinv3; subst hdw4
  have hsa : StructAt prog.tags m4 dw4.stBid 0 internalStateSchema true FieldVals.empty := by
    obtain ⟨blk, hb, hk, hp, hsz, hal⟩ := hinv4.1.2.1
    refine HeapRwBlock.to_structAt_of_aligned hok_d ⟨blk, hb, hk, hp, by exact hsz, by exact hal⟩ ?_
    intro blk' hb'
    have rStrm : readField? prog.tags m4 (.ptr dw4.stBid 0) "internal_state" "strm" = some (.ptr sb soff) :=
      hinv4.1.2.2.2.2.2.2.2.1
    have hrs := readVal_of_readField?_schema hok_d rfl (by deflate_schema_field_tac) rStrm
    have h0 : Int64.ofInt ((0 : Int64).toInt + ((0 : Nat) : Int)) = 0 := by decide
    rw [h0] at hrs
    exact isAligned_8_of_readVal_ptr (tags := prog.tags) (el := CTy.typedef "z_stream" (CTy.structTy "z_stream_s")) hb' hrs
  dsimp only [dmLeadRetBlk, dmLeadThen, dmLeadIf, dmStmts, deflateMainAnn, deflateTU_fn_deflate, annotateCStmt,
    annotateCStmtAux, annotateCStmtListAux, List.append_eq, List.cons_append, List.nil_append]
  simp only [List.drop, List.contains_nil, Bool.false_eq_true, ↓reduceIte, dmRegs3]
  rw [vcStmtGen_block_cons_mk, vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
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
  have em1 : BitVec.ofInt IntKind.i32.bits (-(BitVec.ofInt IntKind.i32.bits 1).toInt) = -1 := by decide
  rw [em1]
  refine ⟨⟨by decide, by decide⟩, ?_⟩
  refine StructAt.vc_write_match_at (fd := ⟨"last_flush", 76, .int .i32, 4, 4⟩) (fld := "last_flush") hsa
    (by deflate_schema_field_tac) rfl (by decide) (fun _ hp => by cases hp) ?_
  refine vcCast_of_pure (rv := .int .i32 (-1))
    (by simp [vcPureCast?, CTy.unqual, CTy.isVoid, CTy.intKind?, Sem.ofIntCast, IntKind.signed, valIntNum]) ?_
  refine ⟨⟨_, rfl⟩, fun m5 _ hs5 hmut5 => ?_⟩
  have hm5 : MemMutRange m4 m5 dw4.stBid 76 80 := by
    have h0 : (0 : Int64).toInt.toNat = 0 := by decide
    simpa only [h0, Nat.zero_add] using hmut5
  have hrd5 : readField? prog.tags m5 (.ptr dw4.stBid 0) "internal_state" "last_flush" = some (.int .i32 (-1)) :=
    structAt_readField?_eq hs5 rfl (by deflate_schema_field_tac) (FieldVals.set_self _ _ _)
  have hP := hpost' m5 hm5 hrd5
  vc_steps
  rw [hK]
  refine ⟨⟨hP.1.toC, DeflateXCL0.toL f1 (fun dw' hi => by
    have e := deflateStateInv_unique_de hinv3 hi; subst e; unfold readIntField?; rw [hrd]; simp) hP.2⟩, ?_,
    fun he => (hfpE he).congr (hm5.2.1 _ (Ne.symm (dm_pre_stne hpre hlibc hinv)))⟩
  have hsbo := dm_pre_sbo hpre hinv
  have hne := dm_pre_stne hpre hlibc hinv
  have hsbst : sb ≠ dw4.stBid := fun e => hsbo (e ▸ by simp [DeflateWitness.ownedList])
  obtain ⟨stb4, hstb4, _⟩ := hinv4.1.2.1
  have hlfr := dm_lf_rf0 h hm5 hstb4 hne
  refine dmXEC_fld (fun sb' soff' fl' dw' ha hi fld hfld => ?_) (fun _ _ _ r dw' aO' ha _ _ _ h1 h2 => ?_)
  · obtain ⟨rfl, rfl, rfl⟩ := dm_args_inj ha
    have e := deflateStateInv_unique_de hinv3 hi; subst e
    rw [hlfr fld (by simp at hfld; rcases hfld with rfl | rfl | rfl | rfl <;> decide)]
    exact hfldFP fld (by simp at hfld ⊢; rcases hfld with rfl | rfl | rfl | rfl <;> decide)
  · obtain ⟨rfl, rfl, rfl⟩ := dm_args_inj ha
    rw [readNatField?_congr_block _ (hm5.2.1 sb hsbst), hao4] at h1
    injection h1 with e; exact absurd e.symm h2

end Zlib.Proof

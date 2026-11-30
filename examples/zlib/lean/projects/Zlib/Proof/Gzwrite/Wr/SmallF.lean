import Zlib.Proof.Gzwrite.Wr.SmallE

/-! # `gz_write`, small-write loop body, part 6 (`Zlib.Proof.GzwriteWrSmallF`)

`if (len == 0) break; if (gz_comp(state, Z_NO_FLUSH) == -1) return state->again ? put - len : 0;`: the `break`
into the join, the stall return (`put - len ≤ put`), and the back edge into the named obligation `HN` (the new head
state after a successful `gz_comp`). -/

namespace Zlib.Proof.GzwriteWr
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzwrite Zlib.Proof Zlib.Proof.GzlibCore
set_option maxRecDepth 200000

private theorem gzww_ne_m1'' {r : BitVec 32} (hr : r ≠ BitVec.ofInt 32 (-1)) (h : r.toInt = 0 ∨ r.toInt = -1) :
    r.toInt = 0 := by
  rcases h with h | h
  · exact h
  · exact absurd (BitVec.eq_of_toInt_eq (by rw [h]; decide)) hr

theorem gzww_small_s10 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) {userExt : ExtHandler}
    (Cc : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) gzwriteTU_fn_gz_comp
      (GzCompPre prog gEnv m0 os0) (GzCompPostC2 prog gEnv m0 os0))
    {contracts : ContractEnv} (hctr : contracts "gz_comp" = some Cc.spec.toCallContract)
    {L : Nat → Option LoopAnn} {P : GzwwHeadRel} (hl0 : L 0 = some (gzwwSmallAnn prog.tags P))
    {m : Mem} {os : OSState} {gw : GzWitness} {bufPtr b' : Val} {len l2 : BitVec 64} {roomV : Val}
    {m4 : Mem} {oss : OSState} {gw4 : GzWitness} {hv cp : BitVec 32} {sz : Nat}
    (hstep : GzWriteStepPre prog gEnv m0 os0 m os gw)
    (F4 : FrozenGzWriteStepPost prog gEnv m0 os0 m os gw m4 oss gw4) (hb4 : gw4.gzBid = gw.gzBid)
    (hsz4 : readNatField? prog.tags m4 (.ptr gw.gzBid 0) "gz_state" "size" = some sz) (hpos : 0 < sz)
    (hrest4 : GzWriteRest prog.tags m4 gw.gzBid)
    (hl2 : l2.toNat ≤ len.toNat)
    {kk k' : ContPost} (hk' : k'.onReturn = kk.onReturn)
    (hkk : kk.onReturn = (fnEntryPost gzwriteTU_fn_gz_write (GzWritePostC prog gEnv m0 os0) m os
      [.ptr gw.gzBid 0, bufPtr, .int .u64 len]).onReturn)
    (hbrk : ∀ s, kk.onBreak (s.exitBlock 6 0) → k'.onBreak s)
    (hJb : ∀ s, GzwwJoin prog gEnv m0 os0 m os gw len s → kk.onBreak s)
    (hnorm : ∀ s, kk.normal (s.exitBlock 6 0) → k'.normal s)
    (HN : ∀ m5 os5 gw5, FrozenGzWriteStepPost prog gEnv m0 os0 m4 oss gw4 m5 os5 gw5 → l2 ≠ 0 →
      GzCompPost prog gEnv m0 os0 m4 oss [.ptr gw4.gzBid 0, .int .i32 (BitVec.ofInt 32 0)] (.int .i32 0) m5 os5 →
      kk.normal { regs := gzwwRegs gw.gzBid b' l2 len roomV .undef, stack := [], mem := m5, os := os5 }) :
    vcStmtListGen true prog zlibPointerConfig contracts prog.globalEnv (.typedef "z_size_t" (.int .u64)) k'
      { regs := gzwwSRegs gw.gzBid b' l2 len roomV (.int .u32 hv) (.int .u32 cp), stack := [], mem := m4,
        os := oss } (gzwwSmallBodyRest10 L) := by
  have hfs : ∀ mm : Mem, mm.freeStack [] = mm := fun mm => by cases mm; simp [Mem.freeStack]
  have hex : ∀ (mx : Mem) (ox : OSState),
      (SymState.mk (gzwwSRegs gw.gzBid b' l2 len roomV (.int .u32 hv) (.int .u32 cp)) [] mx ox).exitBlock 6 0 =
      SymState.mk (gzwwRegs gw.gzBid b' l2 len roomV .undef) [] mx ox := by
    intro mx ox; simp [SymState.exitBlock, hfs]
  unfold gzwwSmallBodyRest10 gzwwSmallBody gzwwSmall
  dsimp only [gzwwRest6, gzwwCfg, gzwriteTU_fn_gz_write, annotateCStmt, annotateCStmtAux, annotateCStmtListAux,
    List.drop]
  simp only [hl0, List.drop]
  -- if (len == 0) break;
  rw [vcStmtListGen_cons_mk, vcStmtGen_ifStmt_none_mk, vcExprR_binary_mk, vcExprR_var_mk]
  dsimp only [RegEnv.lookup, List.lookup, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte]
  rw [vcVarCont_some]
  refine ⟨by decide, List.not_mem_nil, Val.noConfusion, ?_⟩
  rw [vcExprR_lit_mk]
  refine GzwriteApi.gzwa_vcBinary_u64_eq0 rfl (fun hl0' => ?_) (fun hl0' => ?_)
  · refine vcBranch_int_ne_zero (by decide) ?_
    rw [vcStmtGen_breakStmt_mk]
    refine hbrk _ ?_
    rw [hex m4 oss]
    exact hJb _ ⟨rfl, gw4, b', l2, roomV, .undef, rfl, F4, fun _ => hrest4⟩
  refine vcBranch_int_eq_zero rfl ?_
  -- if (gz_comp(state, Z_NO_FLUSH) == -1) return state->again ? put - len : 0;
  have F0 := F4
  obtain ⟨⟨hlib4, _, _, _, _, hinv4, hmode4, hfresh4, _, hsv4, _, _, _, _, hms4⟩, _⟩ := F0
  have hstep4 : GzWriteStepPre prog gEnv m0 os0 m4 oss gw4 := ⟨hlib4, hinv4, hmode4, hfresh4, hsv4, hms4⟩
  have hsz4' : readNatField? prog.tags m4 (.ptr gw4.gzBid 0) "gz_state" "size" = some sz := by rw [hb4]; exact hsz4
  rw [vcStmtListGen_singleton_mk, vcStmtGen_ifStmt_none_mk, vcExprR_binary_mk, vcExprR_call_mk]
  unfold vcExprR
  dsimp only [RegEnv.lookup, List.lookup, CTy.unqual, String.reduceBEq, ↓reduceIte]
  refine vcVarCont_fnProto h (by decide) (by decide) h.prog_fnProtos_gz_comp ?_
  (try dsimp only [CTy.unqual]); rw [hctr]
  refine ⟨Cc.sym_eq, Cc.retTy_eq.symm, by rw [Cc.paramTys_eq], Cc.variadic_eq.symm, ?_⟩
  rw [vcCallArgs_cons_mk, vcExprR_var_mk]
  dsimp only [RegEnv.lookup, List.lookup, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte]
  rw [vcVarCont_some]
  refine ⟨by decide, List.not_mem_nil, Val.noConfusion, ?_⟩
  rw [vcCallArgs_cons_mk, vcExprR_lit_mk, show Sem.ofIntCast IntKind.i32 0 = Val.int IntKind.i32 (BitVec.ofInt 32 0)
    from rfl]
  rw [vcCallArgs_nil_mk]
  dsimp only [List.nil_append, List.cons_append, CTy.decay]
  rw [GzwriteApi.gzwa_coerce_comp Cc gw.gzBid (BitVec.ofInt 32 0)]
  dsimp only
  rw [Cc.pre_eq]
  have hargs4 : ([.ptr gw.gzBid 0, .int .i32 (BitVec.ofInt 32 0)] : List Val) =
      [.ptr gw4.gzBid 0, .int .i32 (BitVec.ofInt 32 0)] := by rw [hb4]
  refine ⟨by rw [hargs4]; exact GzwriteApi.gzwa_compPre hstep4 (by decide) (by decide), fun rv m5 os5 hpo => ?_⟩
  rw [Cc.post_eq, hargs4] at hpo
  have hpreF : GzWriteStepPreCore false prog gEnv m0 os0 m4 oss gw4 :=
    ⟨hlib4, GzStateInvBase.weaken id id (fun _ => rfl) hinv4, hmode4, hfresh4, hsv4, hms4⟩
  obtain ⟨gw5, _, hin5, hblk5, S⟩ := hpo.1.2 gw4 _ rfl hpreF sz hsz4' hpos
  have hinv5 := GzwriteApi.gzwa_comp_inv5 hinv4 hmode4 hpo.1.1.1.1 S (Or.inr ⟨sz, hsz4', hpos, hin5, hblk5⟩)
  have S5 : FrozenGzWriteStepPost prog gEnv m0 os0 m4 oss gw4 m5 os5 gw5 := gzww_step_setInv S hinv5
  have F5 : FrozenGzWriteStepPost prog gEnv m0 os0 m os gw m5 os5 gw5 := gzw_frozenStepPost_trans F4 S5
  have hb5 : gw5.gzBid = gw.gzBid := by rw [S.1.2.2.2.1, hb4]
  have hR5 : GzWriteRest prog.tags m5 gw.gzBid := by
    have := GzwriteApi.gzwa_rest_comp h hinv4 hmode4 hpo.1.1.1.1 S hin5 hsz4' hpos (by rw [hb4]; exact hrest4)
    rw [hb4] at this; exact this
  obtain ⟨r, hr'⟩ : ∃ r : BitVec 32, rv = .int .i32 r := by
    obtain ⟨_, _, r, _, _, hrv, _⟩ := hpo.1.1.1.1; exact ⟨r, hrv⟩
  subst hr'
  have hpost := hpo.1.1.1.1
  obtain ⟨_, _, r0, _, _, hrv, hr, _⟩ := id hpost
  cases hrv
  refine vcExprR_neg_lit (by decide) (by decide) (by decide) (by decide) ?_
  rw [Cc.retTy_eq]
  refine vcBinary_i32_eq (a := (r : BitVec IntKind.i32.bits)) (b := BitVec.ofInt IntKind.i32.bits (-1)) ?_
  by_cases hr1 : r = BitVec.ofInt 32 (-1)
  · subst hr1
    simp only [decide_true, ↓reduceIte]
    refine vcBranch_int_ne_zero (by decide) ?_
    have hok_g := gzStateLayoutOK_of_init h
    have hgzb5 := hinv5.2.1
    obtain ⟨_, _, ⟨_, _, _, hpath5⟩, _, _, _, _, _, _, again, _, _, _, _, _, _, _,
      _, _, _, _, _, fa, _⟩ := id hinv5
    rw [hb5] at hgzb5 hpath5 fa
    have hsatA := (gzState_to_structAt_empty h hgzb5 hpath5).withField
      (by gz_schema_field_tac : gzStateSchema.field? "again" = some _)
      (readVal_i32_of_readIntField?_schema hok_g rfl (by gz_schema_field_tac) rfl fa).2.2
    rw [vcStmtGen_returnStmt_some_mk, vcExprR_cond_mk]
    gz_read h, hsatA, "again"
    by_cases ha0 : BitVec.ofInt IntKind.i32.bits again = 0
    · refine vcBranch_int_eq_zero ha0 ?_
      rw [vcExprR_lit_mk]
      refine vcReturn_int (k := .u64) rfl ?_
      dsimp only [SymState.exitFn, freeStack_nil, List.map]
      rw [hk', hkk, hfs]
      exact gzww_post_of_step (r := 0) hstep F5 (Nat.zero_le _) (fun _ => hR5)
    · refine vcBranch_int_ne_zero ha0 ?_
      rw [vcExprR_binary_mk, vcExprR_var_mk]
      dsimp only [RegEnv.lookup, List.lookup, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte]
      rw [vcVarCont_some]
      refine ⟨by decide, List.not_mem_nil, Val.noConfusion, ?_⟩
      rw [vcExprR_var_mk]
      dsimp only [RegEnv.lookup, List.lookup, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte]
      rw [vcVarCont_some]
      refine ⟨by decide, List.not_mem_nil, Val.noConfusion, ?_⟩
      refine gzww_vcBinary_u64_sub rfl rfl ?_
      refine vcReturn_int (k := .u64) rfl ?_
      simp only [Sem.ofIntCast, valIntNum, IntKind.signed, IntKind.bits, Bool.false_eq_true, ↓reduceIte,
        BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.setWidth_eq]
      dsimp only [SymState.exitFn, freeStack_nil, List.map]
      rw [hk', hkk, hfs]
      refine gzww_post_of_step (r := len - l2) hstep F5 ?_ (fun _ => hR5)
      have key : ∀ (L2 Ln : Nat), L2 ≤ Ln → Ln < 2 ^ 64 → (2 ^ 64 - L2 + Ln) % 2 ^ 64 ≤ Ln := by
        intros; omega
      rw [BitVec.toNat_sub]; exact key _ _ hl2 len.isLt
  have hne : decide (r.toInt = (BitVec.ofInt 32 (-1)).toInt) = false := by
    simp only [decide_eq_false_iff_not]; intro he; exact hr1 (BitVec.eq_of_toInt_eq he)
  simp only [hne, Bool.false_eq_true, ↓reduceIte]
  refine vcBranch_int_eq_zero rfl ?_
  have hr0 := gzww_ne_m1'' hr1 hr
  have hrz : r = 0 := BitVec.eq_of_toInt_eq (by rw [hr0]; rfl)
  subst hrz
  refine hnorm _ ?_
  rw [hex m5 os5]
  exact HN m5 os5 gw5 S5 hl0' hpost

end Zlib.Proof.GzwriteWr

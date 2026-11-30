import Zlib.Proof.Deflate.Stored.Tail.C

/-!
# `deflate_stored` tail segment C2b: `if (last) s->bi_used = 8; return last ? finish_started : need_more;`
(`Zlib.Proof.DeflateStoredTailE`)
-/

namespace Zlib.Proof

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate

set_option maxRecDepth 200000
set_option maxHeartbeats 3200000

def dsTLast : AnnStmt :=
  .ifStmt (.var "last") (.expr (.assign .eq ((CExpr.var "s").arrow "bi_used") (.lit 8))) none

def dsTRet : AnnStmt :=
  .returnStmt (some (.cond (.var "last") (.var "finish_started") (.var "need_more")))

theorem dsTailRestE_shape (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) :
    (dsTailRest prog gEnv m0 os0).drop 9 =
      [(dsTailRest prog gEnv m0 os0).getD 9 .nop, (dsTailRest prog gEnv m0 os0).getD 10 .nop,
       (dsTailRest prog gEnv m0 os0).getD 11 .nop, (dsTailRest prog gEnv m0 os0).getD 12 .nop,
       (dsTailRest prog gEnv m0 os0).getD 13 .nop] ++ [dsTLast, dsTRet] := rfl

theorem dsEval_enum {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) {cfg contracts} {s : SymState} {x : String} {ev : Int}
    (hreg : s.regs.lookup x = none) (hstk : s.stack.lookup x = none) (hng : x ∉ allGlobalVarNames)
    (henum : Sem.enumConst? (progOfTUs Zlib.allFiles).tags x = some ev) :
    DsEval prog cfg contracts gEnv s (.var x) (Sem.ofIntCast .i32 ev) (.int .i32) :=
  vcExprR_var_enum h.base hreg hstk hng henum ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- State before `if (last) s->bi_used = 8;`: the return facts for `r = last ? 2 : 0` already hold. -/
def DsTailE (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (s0 : SymState) (stBid : BlockId)
    (flush : BitVec IntKind.i32.bits) (s : SymState) : Prop :=
  s.stack = [] ∧ s.os = s0.os ∧ s.regs.lookup "s" = some (.ptr stBid 0, dsSPtrTy) ∧
  s.regs.lookup "finish_started" = none ∧ s.regs.lookup "need_more" = none ∧
  ∃ l : BitVec IntKind.i32.bits, s.regs.lookup "last" = some (.int .i32 l, .int .i32) ∧ (l = 0 ∨ l = 1) ∧
  DsTailSt prog gEnv m0 os0 s0.mem s.mem s.os stBid flush ∧
  (∀ dw : DeflateWitness, stBid = dw.stBid → DeflateRestSlack prog.tags s.mem dw) ∧
  ∀ (dw : DeflateWitness) sb soff aInE aIn aOE aOut look mav,
    stBid = dw.stBid → DeflateStateInv prog.tags gEnv s.mem (.ptr sb soff) dw →
    readField? prog.tags s0.mem (.ptr dw.stBid 0) "internal_state" "strm" = some (.ptr sb soff) →
    readNatField? prog.tags s0.mem (.ptr sb soff) "z_stream_s" "avail_in" = some aInE →
    readNatField? prog.tags s0.mem (.ptr sb soff) "z_stream_s" "avail_out" = some aOE →
    readNatField? prog.tags s.mem (.ptr sb soff) "z_stream_s" "avail_in" = some aIn →
    readNatField? prog.tags s.mem (.ptr sb soff) "z_stream_s" "avail_out" = some aOut →
    readNatField? prog.tags s.mem (.ptr dw.stBid 0) "internal_state" "lookahead" = some look →
    readNatField? prog.tags s.mem (.ptr dw.stBid 0) "internal_state" "match_available" = some mav →
    ∃ pend, readNatField? prog.tags s.mem (.ptr dw.stBid 0) "internal_state" "pending" = some pend ∧
      DsRetFacts prog s0.mem s.mem (.ptr dw.stBid 0) dw aInE aIn aOE aOut look mav pend
        (if l = 1 then 2 else 0) flush

theorem ds_retFacts_congr {prog : Prog} {mE m1 m2 : Mem} {dw : DeflateWitness}
    {a b c d e f g : Nat} {r flush : BitVec 32}
    (hst : ∀ fld, fld ≠ "bi_used" → readField? prog.tags m2 (.ptr dw.stBid 0) "internal_state" fld =
      readField? prog.tags m1 (.ptr dw.stBid 0) "internal_state" fld)
    (hR : DsRetFacts prog mE m1 (.ptr dw.stBid 0) dw a b c d e f g r flush) :
    DsRetFacts prog mE m2 (.ptr dw.stBid 0) dw a b c d e f g r flush := by
  have hN : ∀ fld, fld ≠ "bi_used" → readNatField? prog.tags m2 (.ptr dw.stBid 0) "internal_state" fld =
      readNatField? prog.tags m1 (.ptr dw.stBid 0) "internal_state" fld := fun fld hf => by
    unfold readNatField?; rw [hst fld hf]
  have hI : ∀ fld, fld ≠ "bi_used" → readIntField? prog.tags m2 (.ptr dw.stBid 0) "internal_state" fld =
      readIntField? prog.tags m1 (.ptr dw.stBid 0) "internal_state" fld := fun fld hf => by
    unfold readIntField?; rw [hst fld hf]
  have key : ∀ x, deflateEmitTuple prog.tags m2 dw x flush.toInt = deflateEmitTuple prog.tags m1 dw x flush.toInt := by
    intro x; simp only [deflateEmitTuple]
    rw [hN "lookahead" (by decide), hN "match_available" (by decide), hI "level" (by decide),
      hN "strstart" (by decide), hI "block_start" (by decide), hN "sym_next" (by decide), hI "status" (by decide),
      hI "wrap" (by decide), hN "pending" (by decide), hI "last_flush" (by decide)]
  unfold DsRetFacts at hR ⊢
  rw [key, hst "pending_out" (by decide), hN "sym_next" (by decide), hI "level" (by decide),
    hI "block_start" (by decide), hN "strstart" (by decide)]
  exact hR

/-- `s->bi_used = 8;` as a statement. -/
theorem ds_bi_used_stmt {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) {Kc : ContPost}
    {r : RegEnv} {m : Mem} {os : OSState} {dw : DeflateWitness} {sb : BlockId} {soff : Int64}
    (hsr : r.lookup "s" = some (.ptr dw.stBid 0, dsSPtrTy))
    (hinv : DeflateStateInv prog.tags gEnv m (.ptr sb soff) dw)
    (htc : TypedCell prog.tags m (.ptr sb soff) (.structTy "z_stream_s")) (hsbo : sb ∉ dw.ownedList)
    (hk : ∀ m', SymHeap2 prog.tags m os m' os sb soff zStreamSchema FieldVals.empty []
        dw.stBid 0 internalStateSchema (FieldVals.empty.set "bi_used" (.int .i32 8)) ["bi_used"] →
      MemMutRange m m' dw.stBid 5944 5948 → Kc.normal (SymState.mk r [] m' os)) :
    vcStmtGen true prog zlibPointerConfig (dsSpecs h userExt).toContracts gEnv dsRetTy Kc
      (SymState.mk r [] m os) (.expr (.assign .eq ((CExpr.var "s").arrow "bi_used") (.lit 8))) := by
  have hokz := zStreamLayoutOK_of_init h
  have zs := TypedCell.to_structAt_empty hokz htc
  have ss := TreesCore.DeflateStateInvCore.to_structAt_empty h hinv.1
  have hsb_st : sb ≠ dw.stBid := fun e => hsbo (by simp [e, DeflateWitness.ownedList])
  have sh0 := SymHeap2.init (os := os) hsb_st zs ss
  rw [vcStmtGen_expr_mk]
  refine vcExprDiscard_assign_arrow_var_structAt hsr (by decide) List.not_mem_nil rfl rfl ss
    (by deflate_schema_field_tac) (by decide) ?_
  rw [vcExprR_lit_mk]
  refine StructAt.vc_write_match_at (fld := "bi_used") ss (by deflate_schema_field_tac) rfl (by decide)
    (fun _ hp => absurd hp List.not_mem_nil) ?_
  refine vcCast_of_pure rfl ?_
  refine ⟨⟨_, rfl⟩, fun m' _ hs' hmut => ?_⟩
  exact hk m' (sh0.step_writeField2 (fld := "bi_used") (by deflate_schema_field_tac) hs' hmut) hmut

/-- After `s->bi_used = 8`: tail state, invariant and field frame at the written memory. -/
theorem ds_after_biused {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) {mE m m' : Mem} {os : OSState}
    {flush : BitVec IntKind.i32.bits} {dw : DeflateWitness} {sb : BlockId} {soff : Int64}
    (hT : DsTailSt prog gEnv m0 os0 mE m os dw.stBid flush)
    (hinv : DeflateStateInv prog.tags gEnv m (.ptr sb soff) dw) (hsbo : sb ∉ dw.ownedList)
    (sh1 : SymHeap2 prog.tags m os m' os sb soff zStreamSchema FieldVals.empty []
      dw.stBid 0 internalStateSchema (FieldVals.empty.set "bi_used" (.int .i32 8)) ["bi_used"])
    (hmut : MemMutRange m m' dw.stBid 5944 5948) :
    DsTailSt prog gEnv m0 os0 mE m' os dw.stBid flush ∧ DeflateStateInv prog.tags gEnv m' (.ptr sb soff) dw ∧
    (∀ fld, fld ≠ "bi_used" → readField? prog.tags m' (.ptr dw.stBid 0) "internal_state" fld =
      readField? prog.tags m (.ptr dw.stBid 0) "internal_state" fld) ∧ m'.blocks sb = m.blocks sb := by
  have hcs := internalStateSchemaComplete_of_init h
  have hrf' : ∀ fld, fld ≠ "bi_used" → readField? prog.tags m' (.ptr dw.stBid 0) "internal_state" fld =
      readField? prog.tags m (.ptr dw.stBid 0) "internal_state" fld := fun fld hf =>
    sh1.readField?_unchanged2 hcs rfl (by simp [hf])
  have hN' : ∀ fld, fld ≠ "bi_used" → readNatField? prog.tags m' (.ptr dw.stBid 0) "internal_state" fld =
      readNatField? prog.tags m (.ptr dw.stBid 0) "internal_state" fld := fun fld hf => by
    unfold readNatField?; rw [hrf' fld hf]
  have hI' : ∀ fld, fld ≠ "bi_used" → readIntField? prog.tags m' (.ptr dw.stBid 0) "internal_state" fld =
      readIntField? prog.tags m (.ptr dw.stBid 0) "internal_state" fld := fun fld hf => by
    unfold readIntField?; rw [hrf' fld hf]
  have hnd := hinv.1.1
  simp only [DeflateWitness.ownedList, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
    not_or] at hnd
  have hsb' := hsbo
  simp only [DeflateWitness.ownedList, List.mem_cons, List.not_mem_nil, or_false, not_or] at hsb'
  have heq : ∀ x, x ≠ dw.stBid → m'.blocks x = m.blocks x := hmut.2.1
  have hsbE := heq sb hsb'.1
  obtain ⟨sblk, hsblk, hsk, hsp, hssz, hsal⟩ := hinv.1.2.1
  obtain ⟨sblk', hsblk', hmeta, _⟩ := hmut.2.2 sblk hsblk
  have hrv : ∀ (off : Nat), 212 ≤ off → off < 5968 → ∀ (ty : CTy), off + sizeofTy prog.tags ty ≤ 5944 →
      Sem.readVal prog.tags m' dw.stBid (Int64.ofNat off) ty = Sem.readVal prog.tags m dw.stBid (Int64.ofNat off) ty := by
    intro off h1 h2 ty hsz
    have hto := int64_ofNat_toInt_dw (n := off) (by omega)
    exact ds_readVal_memMut hmut hsblk (by rw [hto]; omega) (by rw [hto, Int.toNat_natCast]; omega)
      (Or.inr (by rw [hto, Int.toNat_natCast]; omega))
  have hbu2 : readIntField? prog.tags m' (.ptr dw.stBid 0) "internal_state" "bi_used" = some 8 := by
    have hrf := sh1.s2.readField?_eq (fld := "bi_used") rfl (by deflate_schema_field_tac) (FieldVals.set_self _ _ _)
    unfold readIntField?; rw [hrf]; rfl
  have hinv' : DeflateStateInv prog.tags gEnv m' (.ptr sb soff) dw :=
    ds_inv_setBiUsed hinv (fun fld _ => readField?_congr_block _ hsbE)
      (heq _ (fun e => hnd.1.1 e.symm)) (heq _ (fun e => hnd.1.2.1 e.symm))
      (heq _ (fun e => hnd.1.2.2.1 e.symm)) (heq _ (fun e => hnd.1.2.2.2 e.symm))
      ⟨sblk', hsblk', hmeta.2.2.2.1.trans hsk, hmeta.2.2.1.trans hsp, by rw [hmeta.1]; exact hssz,
        by rw [hmeta.2.1]; exact hsal⟩
      hrf' hrv hbu2
  have hT' := ds_tailSt_stwrite hT hmut (fun dw' sb' soff' e hinvm => by
      have ed := ds_dw_unique hinvm.1 hinv.1 e.symm
      subst ed
      have es := Option.some.inj (hinvm.1.2.2.2.2.2.2.2.1.symm.trans hinv.1.2.2.2.2.2.2.2.1)
      simp only [Val.ptr.injEq] at es
      obtain ⟨rfl, rfl⟩ := es
      exact hinv')
    (fun fld hf => hrf' fld (fun e => by subst e; exact absurd hf (by decide)))
  exact ⟨hT', hinv', hrf', hsbE⟩

/-- `if (last) s->bi_used = 8; return last ? finish_started : need_more;` -/
theorem ds_tailE_vc {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) {K : ContPost} {s0 s : SymState}
    {stBid : BlockId} {flush : BitVec IntKind.i32.bits}
    (hE : DsTailE prog gEnv m0 os0 s0 stBid flush s)
    (hR : ∀ rv m' os', FrozenDeflateBlockPost prog gEnv m0 os0 s0.mem s0.os
      [.ptr stBid 0, .int .i32 flush] rv m' os' → K.onReturn rv m' os') :
    vcStmtListGen true prog zlibPointerConfig (dsSpecs h userExt).toContracts gEnv dsRetTy K s
      [dsTLast, dsTRet] := by
  obtain ⟨hstk, hos, hsr, hfs, hnm, l, hl, hl01, hT, hslk, hret⟩ := hE
  obtain ⟨r, stk, m, os⟩ := s
  simp only at hstk hos hsr hfs hnm hl hT hslk hret
  subst hstk
  have hT2 := hT
  obtain ⟨_, dw, sb, soff, _, _, _, _, _, _, _, _, hstd, _, hstrmE, _, _, _, _, htc, hinv, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hsbo, _⟩ := hT2
  subst hstd
  rw [vcStmtListGen_cons_mk]
  unfold dsTLast
  rw [vcStmtGen_ifStmt_none_mk]
  refine vcExprR_mono (fun v t s' mv' mh' ⟨hs, hmv, hmh, hv', ht⟩ => ?_)
    (dsEval_var_mk (prog := prog) (cfg := zlibPointerConfig) (contracts := (dsSpecs h userExt).toContracts)
      (baseEnv := gEnv) (stk := []) (m := m) (os := os) hl rfl Val.noConfusion)
  subst hs hmv hmh hv' ht
  unfold vcBranch vcTruthy
  refine ⟨fun hnz => ?_, fun hz => ?_⟩
  · have hl1 : l = 1 := hl01.resolve_left hnz
    subst hl1
    refine ds_bi_used_stmt h userExt hsr hinv htc hsbo (fun m' sh1 hmut => ?_)
    obtain ⟨hT', hinv', hrf', hsbE⟩ := ds_after_biused h hT hinv hsbo sh1 hmut
    dsimp only
    rw [vcStmtListGen_singleton_mk]
    unfold dsTRet
    rw [vcStmtGen_returnStmt_some_mk]
    refine vcExprR_mono (fun v t s' mv' mh' ⟨hs, hmv, hmh, hv', ht⟩ => ?_)
      (dsEval_cond (dsEval_var_mk (m := m') (os := os) (stk := []) hl rfl Val.noConfusion)
        (dsEval_enum h hfs rfl (by decide) enumConst_finish_started)
        (dsEval_enum h hnm rfl (by decide) enumConst_need_more))
    subst hs hmv hmh hv' ht
    simp only [show dsRetTy.isVoid = false from rfl, Bool.false_eq_true, ↓reduceIte]
    refine vcCast_of_pure (rv := .int .u32 2) rfl ?_
    simp only [SymState.exitFn_of_stack_nil]
    refine hR _ _ _ ?_
    rw [← hos]
    have hslk' : DeflateRestSlack prog.tags m' dw := DeflateRestSlack.of_fields (fun fld hf => hrf' fld (by
      intro e; subst e; simp [restSlackFields] at hf)) (hslk dw rfl)
    refine ds_blockPost_of_tail hT' (fun dw0 e0 => ds_restSlack_stBid e0 hslk') (by decide)
      (fun dw'' sb'' soff'' aInE aIn aOE aOut look mav e hinv'' h1 h2 h3 h4 h5 h6 h7 => ?_)
    have ed := ds_dw_unique hinv''.1 hinv'.1 e.symm
    subst ed
    have es := Option.some.inj (hinv''.1.2.2.2.2.2.2.2.1.symm.trans hinv'.1.2.2.2.2.2.2.2.1)
    simp only [Val.ptr.injEq] at es
    obtain ⟨es1, es2⟩ := es
    subst sb'' soff''
    have hzN : ∀ fld, readNatField? prog.tags m' (.ptr sb soff) "z_stream_s" fld =
        readNatField? prog.tags m (.ptr sb soff) "z_stream_s" fld := fun fld => by
      unfold readNatField?; rw [readField?_congr_block _ hsbE]
    have hN' : ∀ fld, fld ≠ "bi_used" → readNatField? prog.tags m' (.ptr dw''.stBid 0) "internal_state" fld =
        readNatField? prog.tags m (.ptr dw''.stBid 0) "internal_state" fld := fun fld hf => by
      unfold readNatField?; rw [hrf' fld hf]
    obtain ⟨pend, hpd, hfacts⟩ := hret dw'' sb soff aInE aIn aOE aOut look mav rfl hinv h1 h2 h3
      ((hzN _).symm.trans h4) ((hzN _).symm.trans h5) ((hN' _ (by decide)).symm.trans h6)
      ((hN' _ (by decide)).symm.trans h7)
    have er : (if (1 : BitVec IntKind.i32.bits) = 1 then (2 : BitVec 32) else 0) = 2 := by decide
    rw [er] at hfacts
    exact ⟨pend, (hN' _ (by decide)).trans hpd, ds_retFacts_congr hrf' hfacts⟩
  · have hz' : l = 0 := Classical.byContradiction hz
    subst hz'
    dsimp only
    rw [vcStmtListGen_singleton_mk]
    unfold dsTRet
    rw [vcStmtGen_returnStmt_some_mk]
    refine vcExprR_mono (fun v t s' mv' mh' ⟨hs, hmv, hmh, hv', ht⟩ => ?_)
      (dsEval_cond (dsEval_var_mk (m := m) (os := os) (stk := []) hl rfl Val.noConfusion)
        (dsEval_enum h hfs rfl (by decide) enumConst_finish_started)
        (dsEval_enum h hnm rfl (by decide) enumConst_need_more))
    subst hs hmv hmh hv' ht
    simp only [show dsRetTy.isVoid = false from rfl, Bool.false_eq_true, ↓reduceIte]
    refine vcCast_of_pure (rv := .int .u32 0) rfl ?_
    simp only [SymState.exitFn_of_stack_nil]
    refine hR _ _ _ ?_
    rw [← hos]
    refine ds_blockPost_of_tail hT (fun dw0 e0 => ds_restSlack_stBid e0 (hslk dw rfl)) (by decide)
      (fun dw'' sb'' soff'' aInE aIn aOE aOut look mav e hinv'' h1 h2 h3 h4 h5 h6 h7 => ?_)
    obtain ⟨pend, hpd, hfacts⟩ := hret dw'' sb'' soff'' aInE aIn aOE aOut look mav e hinv'' h1 h2 h3 h4 h5 h6 h7
    have er : (if (0 : BitVec IntKind.i32.bits) = 1 then (2 : BitVec 32) else 0) = 0 := by decide
    rw [er] at hfacts
    exact ⟨pend, hpd, hfacts⟩

/-- Obligation (tail segment C2a): `min_block`/`left` and the final conditional stored block. -/
def DsTailC2aVC {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) : Prop :=
  ∀ (K : ContPost) (s0 s : SymState) (stBid : BlockId) (flush : BitVec IntKind.i32.bits)
    (mb used : BitVec IntKind.u32.bits),
    s0.regs = dsRegs0 stBid flush mb used → s0.stack = [] →
    DsEntryFacts prog gEnv m0 os0 s0.mem s0.os stBid flush mb used →
    DsTailD prog gEnv m0 os0 s0 stBid flush s →
    (∀ rv m' os', FrozenDeflateBlockPost prog gEnv m0 os0 s0.mem s0.os
      [.ptr stBid 0, .int .i32 flush] rv m' os' → K.onReturn rv m' os') →
    vcStmtListGen true prog zlibPointerConfig (dsSpecs h userExt).toContracts gEnv dsRetTy
      { K with normal := DsTailE prog gEnv m0 os0 s0 stBid flush } s
      [(dsTailRest prog gEnv m0 os0).getD 9 .nop, (dsTailRest prog gEnv m0 os0).getD 10 .nop,
       (dsTailRest prog gEnv m0 os0).getD 11 .nop, (dsTailRest prog gEnv m0 os0).getD 12 .nop,
       (dsTailRest prog gEnv m0 os0).getD 13 .nop]

theorem dsTailC2VC_of {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {h : InitLibzAllProps prog gEnv m0 os0} {userExt : ExtHandler}
    (hC2a : DsTailC2aVC h userExt) : DsTailC2VC h userExt := by
  intro K s0 s stBid flush mb used hr0 hs0 hent hd hR
  rw [dsTailRestE_shape]
  exact vcStmtListGen_append (fun _ => rfl) (fun _ => rfl) (hC2a K s0 s stBid flush mb used hr0 hs0 hent hd hR)
    (fun s' hs' => ds_tailE_vc h userExt hs' hR)

end Zlib.Proof

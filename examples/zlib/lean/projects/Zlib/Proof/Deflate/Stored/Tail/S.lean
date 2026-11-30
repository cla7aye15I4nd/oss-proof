import Zlib.Proof.Deflate.Stored.Tail.R

/-!
# `deflate_stored` C1 fill body: `s->strstart += have; s->insert += MIN(have, s->w_size - s->insert);`
(`Zlib.Proof.DeflateStoredTailS`)
-/

namespace Zlib.Proof

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate

set_option maxRecDepth 200000
set_option maxHeartbeats 3200000

def dsF3Sub : CExpr := CExpr.binary .sub ((CExpr.var "s").arrow "w_size") ((CExpr.var "s").arrow "insert")

def dsF3' : AnnStmt := .expr (.assign .addEq ((CExpr.var "s").arrow "insert")
  (CExpr.cond (.binary .gt (CExpr.var "have").paren dsF3Sub.paren.paren) dsF3Sub.paren.paren (CExpr.var "have").paren).paren)

theorem dsF3_eq (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) : dsF3 prog gEnv m0 os0 = dsF3' := rfl

theorem ds_u32_addcast_toNat (x y : BitVec IntKind.u32.bits) :
    (BitVec.ofInt IntKind.u32.bits (valIntNum .u32 (x + y))).toNat = (x.toNat + y.toNat) % 2 ^ 32 := by
  rw [ds_u32_cast_toNat, BitVec.toNat_add]; rfl

theorem ds_u32_addcast2 (x y : BitVec IntKind.u32.bits) :
    (BitVec.ofInt IntKind.u32.bits (valIntNum .u32 (BitVec.ofInt IntKind.u32.bits (valIntNum .u32 x) +
      BitVec.ofInt IntKind.u32.bits (valIntNum .u32 y)))).toNat = (x.toNat + y.toNat) % 2 ^ 32 := by
  rw [ds_u32_cast_toNat, ds_u32_cast_id, ds_u32_cast_id, BitVec.toNat_add]; rfl

/-- State after the fill body's two field updates (`n`: register count at the block entry). -/
def DsFill3 (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (s0 : SymState) (stBid : BlockId)
    (flush : BitVec IntKind.i32.bits) (n : Nat) (s : SymState) : Prop :=
  ∃ (s1 : SymState) (hv : BitVec IntKind.u32.bits) (ss ins wsz : Nat) (sb : BlockId) (soff : Int64)
      (v2 : FieldVals) (w2 : List String),
    DsFill1 prog gEnv m0 os0 s0 stBid flush n s1 ∧ s.regs = s1.regs ∧ s.stack = [] ∧ s.os = s1.os ∧
    s1.regs.lookup "have" = some (.int .u32 hv, .int .u32) ∧
    readNatField? prog.tags s1.mem (.ptr stBid 0) "internal_state" "strstart" = some ss ∧
    readNatField? prog.tags s1.mem (.ptr stBid 0) "internal_state" "insert" = some ins ∧
    readNatField? prog.tags s1.mem (.ptr stBid 0) "internal_state" "w_size" = some wsz ∧
    readNatField? prog.tags s.mem (.ptr stBid 0) "internal_state" "strstart" = some ((ss + hv.toNat) % 2 ^ 32) ∧
    readNatField? prog.tags s.mem (.ptr stBid 0) "internal_state" "insert" =
      some ((ins + min hv.toNat (BitVec.ofNat IntKind.u32.bits wsz - BitVec.ofNat IntKind.u32.bits ins).toNat) % 2 ^ 32) ∧
    SymHeap2 prog.tags s1.mem s1.os s.mem s.os sb soff zStreamSchema FieldVals.empty [] stBid 0
      internalStateSchema v2 w2 ∧ (∀ x, x ∈ w2 → x = "strstart" ∨ x = "insert") ∧
    ∃ mm, MemMutRange s1.mem mm stBid 172 176 ∧ MemMutRange mm s.mem stBid 5932 5936

/-- Obligation (C1 fill, end): after the two field updates, the block exit is ready for the `high_water`
update (`DsHwPre (DsTailD ...)`). -/
def DsTailFillEndOk (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) : Prop :=
  ∀ (s0 s : SymState) (stBid : BlockId) (flush : BitVec IntKind.i32.bits) (mb used : BitVec IntKind.u32.bits)
    (n : Nat),
    s0.regs = dsRegs0 stBid flush mb used → s0.stack = [] →
    DsEntryFacts prog gEnv m0 os0 s0.mem s0.os stBid flush mb used →
    DsFill3 prog gEnv m0 os0 s0 stBid flush n s →
    DsHwPre prog stBid (DsTailD prog gEnv m0 os0 s0 stBid flush) (s.exitBlock n 0)

theorem dsTailFill2VC_of {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {h : InitLibzAllProps prog gEnv m0 os0} {userExt : ExtHandler}
    (hEnd : DsTailFillEndOk prog gEnv m0 os0) : DsTailFill2VC h userExt := by
  intro K s0 s stBid flush mb used n hr0 hs0 hent hf1 _
  obtain ⟨r, stk, m1, os1⟩ := s
  have hf1' := hf1
  obtain ⟨sp, hv, h3, hH, _, _, _, hreg, hstk, sb, soff, winBid, ss, rv, hstrm, hwin, hss, hpost⟩ := hf1'
  simp only at hreg hstk
  subst hstk
  have hT := h3.1.1.2.2.2.2.2.2.2.1
  have hsr0 := h3.1.1.2.2.1
  obtain ⟨_, dw, sb, soff, _, _, _, _, _, _, _, _, hstd, _, _, _, _, _, _, htc, hinv, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, _, _, _, hsbo, _⟩ := hT
  subst hstd
  have hstrm0 := hinv.1.2.2.2.2.2.2.2.1
  have es := hstrm.symm.trans hstrm0
  simp only [Option.some.injEq, Val.ptr.injEq] at es
  obtain ⟨e1, e2⟩ := es
  subst e1 e2
  obtain ⟨⟨_, _, strmPtr, bufPtr, size, sb', soff', dw', nI, nI', aI, aI', r', hargs, hsp, hwinPre, _, hinvImp, _, _,
    hstfl, _, _, _, _, _, _, _, _, _, hpor, _, _, _⟩, _⟩ := hpost
  have esP : strmPtr = .ptr sb soff := ((List.cons.inj hargs).1).symm
  subst esP
  have es2 := hsp
  simp only [Val.ptr.injEq] at es2
  obtain ⟨e3, e4⟩ := es2
  subst e3 e4
  have edw : dw'.stBid = dw.stBid := by
    have := hwinPre.1.2.2.1.symm.trans hinv.1.2.2.1
    simp only [Option.some.injEq, Val.ptr.injEq, and_true] at this; exact this
  have edw' : dw' = dw := ds_dw_unique hwinPre.1 hinv.1 edw
  subst dw'
  have hinv1 := hinvImp hinv
  have hN1 : ∀ fld, readNatField? prog.tags m1 (.ptr dw.stBid 0) "internal_state" fld =
      readNatField? prog.tags sp.mem (.ptr dw.stBid 0) "internal_state" fld := fun fld => by
    unfold readNatField?; rw [hstfl]
  -- values
  rcases hinv.1.2.2.2.2.2.2.2.2.2.2.2.2.1 with ⟨_, wsz, _, _, _, w2r, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, ssS, _, _, _, _, _, _, _, insV, _, _, _, _, _, _, _, q5, _, _, _, _, _, _, _, rins, _⟩
  have hok := internalStateLayoutOK_of_init h
  have hokz := zStreamLayoutOK_of_init h
  have hcs := internalStateSchemaComplete_of_init h
  have hss1 : readNatField? prog.tags m1 (.ptr dw.stBid 0) "internal_state" "strstart" = some ss := (hN1 _).trans hss
  have hins1 : readNatField? prog.tags m1 (.ptr dw.stBid 0) "internal_state" "insert" = some insV :=
    (hN1 _).trans rins
  have hws1 : readNatField? prog.tags m1 (.ptr dw.stBid 0) "internal_state" "w_size" = some wsz := (hN1 _).trans w2r
  obtain ⟨hss32, hss_rf⟩ := ds_rf_u32 hok rfl (by deflate_schema_field_tac) rfl hss1
  obtain ⟨hins32, hins_rf⟩ := ds_rf_u32 hok rfl (by deflate_schema_field_tac) rfl hins1
  obtain ⟨hws32, hws_rf⟩ := ds_rf_u32 hok rfl (by deflate_schema_field_tac) rfl hws1
  have hsb_st : sb ≠ dw.stBid := fun e => hsbo (by simp [e, DeflateWitness.ownedList])
  have zs := TypedCell.to_structAt_empty hokz (fw_typedCell_meta' htc hpor)
  have ss0 := ((TreesCore.DeflateStateInvCore.to_structAt_empty h hinv1.1).withField (fld := "strstart")
    (by deflate_schema_field_tac) (readVal_of_readField?_schema hok rfl (by deflate_schema_field_tac) hss_rf)).withField
    (fld := "insert") (by deflate_schema_field_tac)
    (readVal_of_readField?_schema hok rfl (by deflate_schema_field_tac) hins_rf)
  have sh0 := SymHeap2.init (os := os1) hsb_st zs ss0
  have hsr : r.lookup "s" = some (.ptr dw.stBid 0, dsSPtrTy) := by rw [hreg]; exact hsr0
  have hHr : r.lookup "have" = some (.int .u32 hv, .int .u32) := by rw [hreg]; exact hH
  -- `s->strstart += have;`
  rw [vcStmtListGen_cons_mk]
  unfold dsF2
  rw [vcStmtGen_expr_mk]
  refine vcExprDiscard_assign_arrow_var_structAt hsr (by decide) List.not_mem_nil rfl rfl sh0.s2
    (by deflate_schema_field_tac) (by decide) ?_
  rw [vcExprR_var_mk, hHr, vcVarCont_some]
  refine ⟨by decide, List.not_mem_nil, Val.noConfusion, ?_⟩
  refine ds_sh2_compound2 (op := .addEq) (bop := .add) (s := SymState.mk r [] m1 os1) (fld := "strstart") sh0 rfl
    (by deflate_schema_field_tac) rfl (by decide) (by rw [FieldVals.set_ne _ _ (by decide), FieldVals.set_self])
    (fun _ hp => absurd hp List.not_mem_nil) ?_
  unfold vcBinary
  dsimp only [FieldDesc.ty, CTy.decay, CTy.unqual, CTy.intKind?]
  refine ⟨ds_s_u32 .add _ _ (Or.inr rfl), ?_⟩
  refine vcCast_of_pure rfl ?_
  refine ⟨⟨_, rfl⟩, fun m2 sh2 hmut2 => ?_⟩
  -- `s->insert += MIN(have, s->w_size - s->insert);`
  rw [vcStmtListGen_singleton_mk, dsF3_eq]
  unfold dsF3'
  rw [vcStmtGen_expr_mk]
  refine vcExprDiscard_assign_arrow_var_structAt hsr (by decide) List.not_mem_nil rfl rfl sh2.s2
    (by deflate_schema_field_tac) (by decide) ?_
  have hws2 : readField? prog.tags m2 (.ptr dw.stBid 0) "internal_state" "w_size" =
      some (.int .u32 (BitVec.ofNat IntKind.u32.bits wsz)) :=
    (sh2.readField?_unchanged2 hcs rfl (by simp)).trans (by
      rw [sh0.readField?_unchanged2 hcs rfl (by simp)]; exact hws_rf)
  have hins2 : readField? prog.tags m2 (.ptr dw.stBid 0) "internal_state" "insert" =
      some (.int .u32 (BitVec.ofNat IntKind.u32.bits insV)) :=
    (sh2.readField?_unchanged2 hcs rfl (by simp)).trans (by
      rw [sh0.readField?_unchanged2 hcs rfl (by simp)]; exact hins_rf)
  have hsub := dsEval_bin (op := .sub) (prog := prog) (cfg := zlibPointerConfig)
    (contracts := (dsSpecs h userExt).toContracts) (baseEnv := gEnv) (s := SymState.mk r [] m2 os1)
    (dsEval_arrow_mk hok hsr (by decide) rfl rfl rfl (by deflate_schema_field_tac) (by decide) hws2)
    (dsEval_arrow_mk hok hsr (by decide) rfl rfl rfl (by deflate_schema_field_tac) (by decide) hins2)
    rfl rfl (ds_s_u32 .sub _ _ (Or.inl rfl)) (ds_v_sub _ _)
  have hgt := dsEval_bin (op := .gt) (dsEval_paren (dsEval_var_mk hHr rfl Val.noConfusion))
    (dsEval_paren (dsEval_paren hsub)) rfl rfl trivial (ds_v_gt _ _)
  have hssT : (BitVec.ofNat IntKind.u32.bits ss).toNat = ss := ds_toNat_ofNat32 ss hss32
  have hinsT : (BitVec.ofNat IntKind.u32.bits insV).toNat = insV := ds_toNat_ofNat32 insV hins32
  have key : ∃ d : BitVec IntKind.u32.bits,
      d.toNat = min hv.toNat (BitVec.ofNat IntKind.u32.bits wsz - BitVec.ofNat IntKind.u32.bits insV).toNat ∧
      DsEval prog zlibPointerConfig (dsSpecs h userExt).toContracts gEnv (SymState.mk r [] m2 os1)
        (CExpr.cond (.binary .gt (CExpr.var "have").paren dsF3Sub.paren.paren) dsF3Sub.paren.paren
          (CExpr.var "have").paren).paren (.int .u32 d) (.int .u32) := by
    by_cases hc : (BitVec.ofNat IntKind.u32.bits wsz - BitVec.ofNat IntKind.u32.bits insV).toNat < hv.toNat
    · exact ⟨_, by omega, dsEval_paren (dsEval_cond_t hgt (ds_ite01_ne hc) (dsEval_paren (dsEval_paren hsub)))⟩
    · exact ⟨hv, by omega, dsEval_paren (dsEval_cond_f hgt (ds_ite01_eq hc) (dsEval_paren (dsEval_var_mk hHr rfl Val.noConfusion)))⟩
  obtain ⟨d, hd, hE⟩ := key
  refine vcExprR_mono (fun v t s' mv' mh' ⟨hs, hmv, hmh, hv', ht⟩ => ?_) hE
  subst hs hmv hmh hv' ht
  refine ds_sh2_compound2 (op := .addEq) (bop := .add) (s := SymState.mk r [] m2 os1) (fld := "insert") sh2 rfl
    (by deflate_schema_field_tac) rfl (by decide) (by rw [FieldVals.set_ne _ _ (by decide), FieldVals.set_self])
    (fun _ hp => absurd hp List.not_mem_nil) ?_
  unfold vcBinary
  dsimp only [FieldDesc.ty, CTy.decay, CTy.unqual, CTy.intKind?]
  refine ⟨ds_s_u32 .add _ _ (Or.inr rfl), ?_⟩
  refine vcCast_of_pure rfl ?_
  refine ⟨⟨_, rfl⟩, fun m3 sh3 hmut3 => ?_⟩
  have hrfS := sh3.s2.readField?_eq (fld := "strstart") rfl (by deflate_schema_field_tac)
    (by rw [FieldVals.set_ne _ _ (by decide), FieldVals.set_self])
  have hrfI := sh3.s2.readField?_eq (fld := "insert") rfl (by deflate_schema_field_tac) (FieldVals.set_self _ _ _)
  refine hEnd s0 _ dw.stBid flush mb used n hr0 hs0 hent ⟨SymState.mk r [] m1 os1, hv, ss, insV, wsz, sb, soff,
    _, _, hf1, rfl, rfl, rfl, hHr, hss1, hins1, hws1, ?_, ?_, sh3, ?_, m2, hmut2, hmut3⟩
  · unfold readNatField?; rw [hrfS]
    simp only [bind, Option.bind, ofIntCast, show (!IntKind.u32.signed) = true from rfl, ↓reduceIte]
    exact congrArg some ((ds_u32_addcast2 _ _).trans (by rw [hssT]))
  · unfold readNatField?; rw [hrfI]
    simp only [bind, Option.bind, ofIntCast, show (!IntKind.u32.signed) = true from rfl, ↓reduceIte]
    exact congrArg some ((ds_u32_addcast2 _ _).trans (by rw [hinsT, hd]))
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact Or.inr rfl
    · exact Or.inl rfl

end Zlib.Proof

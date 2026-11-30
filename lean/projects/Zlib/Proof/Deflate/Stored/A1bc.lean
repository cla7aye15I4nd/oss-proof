import Zlib.Proof.Deflate.Stored.SlideH

/-!
# `deflate_stored` A1 sub-segments b and c: `used < w_size` (`Zlib.Proof.DeflateStoredA1bc`)
-/

namespace Zlib.Proof

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate

set_option maxRecDepth 200000
set_option maxHeartbeats 3200000

def dsBcCond : CExpr :=
  .binary .le (CExpr.binary .sub ((CExpr.var "s").arrow "window_size") ((CExpr.var "s").arrow "strstart"))
    (.var "used")
def dsBcSlide : AnnStmt := .ifStmt dsBcCond (.block [dsSlSs, dsSlCpy, dsSlMt, dsSlIns]) none
def dsBcCpy : AnnStmt := .expr ((CExpr.var "memcpy").call
  [CExpr.binary .add ((CExpr.var "s").arrow "window") ((CExpr.var "s").arrow "strstart"),
   CExpr.binary .sub (((CExpr.var "s").arrow "strm").arrow "next_in") (.var "used"), .var "used"])
def dsBcSs : AnnStmt := .expr (.assign .addEq ((CExpr.var "s").arrow "strstart") (.var "used"))
def dsBcIns : AnnStmt := .expr (.assign .addEq ((CExpr.var "s").arrow "insert")
  (CExpr.cond (.binary .gt (CExpr.var "used").paren dsF3Sub.paren.paren) dsF3Sub.paren.paren (CExpr.var "used").paren).paren)

theorem dsA1bc_shape (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) :
    dsA1bc prog gEnv m0 os0 = .block [dsBcSlide, dsBcCpy, dsBcSs, dsBcIns] := rfl

def dsSsAddX (x : String) : AnnStmt := .expr (.assign .addEq ((CExpr.var "s").arrow "strstart") (.var x))
def dsInsAddX (x : String) : AnnStmt := .expr (.assign .addEq ((CExpr.var "s").arrow "insert")
  (CExpr.cond (.binary .gt (CExpr.var x).paren dsF3Sub.paren.paren) dsF3Sub.paren.paren (CExpr.var x).paren).paren)

/-- `s->strstart += x; s->insert += MIN(x, s->w_size - s->insert);` for an `unsigned` register `x`. -/
theorem ds_ssIns_stmts {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) {Kc : ContPost} {x : String}
    {r : RegEnv} {m : Mem} {os : OSState} {stBid sb : BlockId} {soff : Int64} {hv : BitVec IntKind.u32.bits}
    {ss insV wsz : Nat}
    (hsr : r.lookup "s" = some (.ptr stBid 0, dsSPtrTy))
    (hHr : r.lookup x = some (.int .u32 hv, .int .u32))
    (hss1 : readNatField? prog.tags m (.ptr stBid 0) "internal_state" "strstart" = some ss)
    (hins1 : readNatField? prog.tags m (.ptr stBid 0) "internal_state" "insert" = some insV)
    (hws1 : readNatField? prog.tags m (.ptr stBid 0) "internal_state" "w_size" = some wsz)
    (hsb_st : sb ≠ stBid)
    (htcz : TypedCell prog.tags m (.ptr sb soff) (.structTy "z_stream_s"))
    (htcs : TypedCell prog.tags m (.ptr stBid 0) (.structTy "internal_state"))
    (hk : ∀ m2 m3 (d : BitVec IntKind.u32.bits), MemMutRange m m2 stBid 172 176 → MemMutRange m2 m3 stBid 5932 5936 →
      readNatField? prog.tags m3 (.ptr stBid 0) "internal_state" "strstart" = some ((ss + hv.toNat) % 2 ^ 32) →
      d.toNat = min hv.toNat (BitVec.ofNat IntKind.u32.bits wsz - BitVec.ofNat IntKind.u32.bits insV).toNat →
      readNatField? prog.tags m3 (.ptr stBid 0) "internal_state" "insert" = some ((insV + d.toNat) % 2 ^ 32) →
      (∀ fld, fld ≠ "strstart" → fld ≠ "insert" → readField? prog.tags m3 (.ptr stBid 0) "internal_state" fld =
        readField? prog.tags m (.ptr stBid 0) "internal_state" fld) →
      Kc.normal (SymState.mk r [] m3 os)) :
    vcStmtListGen true prog zlibPointerConfig (dsSpecs h userExt).toContracts gEnv dsRetTy Kc
      (SymState.mk r [] m os) [dsSsAddX x, dsInsAddX x] := by
  have hok := internalStateLayoutOK_of_init h
  have hokz := zStreamLayoutOK_of_init h
  have hcs := internalStateSchemaComplete_of_init h
  obtain ⟨hss32, hss_rf⟩ := ds_rf_u32 hok rfl (by deflate_schema_field_tac) rfl hss1
  obtain ⟨hins32, hins_rf⟩ := ds_rf_u32 hok rfl (by deflate_schema_field_tac) rfl hins1
  obtain ⟨hws32, hws_rf⟩ := ds_rf_u32 hok rfl (by deflate_schema_field_tac) rfl hws1
  have zs := TypedCell.to_structAt_empty hokz htcz
  have ss0 := ((TypedCell.to_structAt_empty hok htcs).withField (fld := "strstart")
    (by deflate_schema_field_tac) (readVal_of_readField?_schema hok rfl (by deflate_schema_field_tac) hss_rf)).withField
    (fld := "insert") (by deflate_schema_field_tac)
    (readVal_of_readField?_schema hok rfl (by deflate_schema_field_tac) hins_rf)
  have sh0 := SymHeap2.init (os := os) hsb_st zs ss0
  rw [vcStmtListGen_cons_mk]
  unfold dsSsAddX
  rw [vcStmtGen_expr_mk]
  refine vcExprDiscard_assign_arrow_var_structAt hsr (by decide) List.not_mem_nil rfl rfl sh0.s2
    (by deflate_schema_field_tac) (by decide) ?_
  rw [vcExprR_var_mk, hHr, vcVarCont_some]
  refine ⟨by decide, List.not_mem_nil, Val.noConfusion, ?_⟩
  refine ds_sh2_compound2 (op := .addEq) (bop := .add) (s := SymState.mk r [] m os) (fld := "strstart") sh0 rfl
    (by deflate_schema_field_tac) rfl (by decide) (by rw [FieldVals.set_ne _ _ (by decide), FieldVals.set_self])
    (fun _ hp => absurd hp List.not_mem_nil) ?_
  unfold vcBinary
  dsimp only [FieldDesc.ty, CTy.decay, CTy.unqual, CTy.intKind?]
  refine ⟨ds_s_u32 .add _ _ (Or.inr rfl), ?_⟩
  refine vcCast_of_pure rfl ?_
  refine ⟨⟨_, rfl⟩, fun m2 sh2 hmut2 => ?_⟩
  rw [vcStmtListGen_singleton_mk]
  unfold dsInsAddX
  rw [vcStmtGen_expr_mk]
  refine vcExprDiscard_assign_arrow_var_structAt hsr (by decide) List.not_mem_nil rfl rfl sh2.s2
    (by deflate_schema_field_tac) (by decide) ?_
  have hws2 : readField? prog.tags m2 (.ptr stBid 0) "internal_state" "w_size" =
      some (.int .u32 (BitVec.ofNat IntKind.u32.bits wsz)) :=
    (sh2.readField?_unchanged2 hcs rfl (by simp)).trans (by
      rw [sh0.readField?_unchanged2 hcs rfl (by simp)]; exact hws_rf)
  have hins2 : readField? prog.tags m2 (.ptr stBid 0) "internal_state" "insert" =
      some (.int .u32 (BitVec.ofNat IntKind.u32.bits insV)) :=
    (sh2.readField?_unchanged2 hcs rfl (by simp)).trans (by
      rw [sh0.readField?_unchanged2 hcs rfl (by simp)]; exact hins_rf)
  have hsub := dsEval_bin (op := .sub) (prog := prog) (cfg := zlibPointerConfig)
    (contracts := (dsSpecs h userExt).toContracts) (baseEnv := gEnv) (s := SymState.mk r [] m2 os)
    (dsEval_arrow_mk hok hsr (by decide) rfl rfl rfl (by deflate_schema_field_tac) (by decide) hws2)
    (dsEval_arrow_mk hok hsr (by decide) rfl rfl rfl (by deflate_schema_field_tac) (by decide) hins2)
    rfl rfl (ds_s_u32 .sub _ _ (Or.inl rfl)) (ds_v_sub _ _)
  have hgt := dsEval_bin (op := .gt) (dsEval_paren (dsEval_var_mk hHr rfl Val.noConfusion))
    (dsEval_paren (dsEval_paren hsub)) rfl rfl trivial (ds_v_gt _ _)
  have hssT : (BitVec.ofNat IntKind.u32.bits ss).toNat = ss := ds_toNat_ofNat32 ss hss32
  have hinsT : (BitVec.ofNat IntKind.u32.bits insV).toNat = insV := ds_toNat_ofNat32 insV hins32
  have key : ∃ d : BitVec IntKind.u32.bits,
      d.toNat = min hv.toNat (BitVec.ofNat IntKind.u32.bits wsz - BitVec.ofNat IntKind.u32.bits insV).toNat ∧
      DsEval prog zlibPointerConfig (dsSpecs h userExt).toContracts gEnv (SymState.mk r [] m2 os)
        (CExpr.cond (.binary .gt (CExpr.var x).paren dsF3Sub.paren.paren) dsF3Sub.paren.paren
          (CExpr.var x).paren).paren (.int .u32 d) (.int .u32) := by
    by_cases hc : (BitVec.ofNat IntKind.u32.bits wsz - BitVec.ofNat IntKind.u32.bits insV).toNat < hv.toNat
    · exact ⟨_, by omega, dsEval_paren (dsEval_cond_t hgt (ds_ite01_ne hc) (dsEval_paren (dsEval_paren hsub)))⟩
    · exact ⟨hv, by omega, dsEval_paren (dsEval_cond_f hgt (ds_ite01_eq hc) (dsEval_paren (dsEval_var_mk hHr rfl Val.noConfusion)))⟩
  obtain ⟨d, hd, hE⟩ := key
  refine vcExprR_mono (fun v t s' mv' mh' ⟨hs, hmv, hmh, hv', ht⟩ => ?_) hE
  subst hs hmv hmh hv' ht
  refine ds_sh2_compound2 (op := .addEq) (bop := .add) (s := SymState.mk r [] m2 os) (fld := "insert") sh2 rfl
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
  refine hk m2 m3 d (ds_memMut_widen hmut2 (by decide) (by decide)) (ds_memMut_widen hmut3 (by decide) (by decide))
    ?_ hd ?_ (fun fld h1 h2 => sh3.readField?_unchanged2 hcs rfl (by simp [h1, h2]))
  · unfold readNatField?; rw [hrfS]
    simp only [bind, Option.bind, ofIntCast, show (!IntKind.u32.signed) = true from rfl, ↓reduceIte]
    exact congrArg some ((ds_u32_addcast2 _ _).trans (by rw [hssT]))
  · unfold readNatField?; rw [hrfI]
    simp only [bind, Option.bind, ofIntCast, show (!IntKind.u32.signed) = true from rfl, ↓reduceIte]
    exact congrArg some ((ds_u32_addcast2 _ _).trans (by rw [hinsT]))

/-- `zmemcpy(s->window + s->strstart, s->strm->next_in - used, used);` -/
theorem ds_bc_cpy_stmt {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) {retTy : CTy}
    {r : RegEnv} {m : Mem} {os : OSState} {Kc : ContPost}
    {stBid winBid sb ib : BlockId} {soff : Int64} {ss io : Nat} {u : BitVec IntKind.u32.bits} {wblk iblk : Block}
    (hsr : r.lookup "s" = some (.ptr stBid 0, dsSPtrTy))
    (hregmc : r.lookup "memcpy" = none)
    (hU : r.lookup "used" = some (.int .u32 u, .int .u32))
    (hwin : readField? prog.tags m (.ptr stBid 0) "internal_state" "window" = some (.ptr winBid 0))
    (hss : readNatField? prog.tags m (.ptr stBid 0) "internal_state" "strstart" = some ss)
    (hstrm : readField? prog.tags m (.ptr stBid 0) "internal_state" "strm" = some (.ptr sb soff))
    (hni : readField? prog.tags m (.ptr sb soff) "z_stream_s" "next_in" = some (.ptr ib (Int64.ofNat io)))
    (hwb : m.blocks winBid = some wblk) (hperm : wblk.perm = .rw) (hwsz : ss + u.toNat ≤ wblk.size)
    (hib : m.blocks ib = some iblk) (hio : u.toNat ≤ io) (hiosz : io ≤ iblk.size)
    (hrd : Readable m (.ptr ib (Int64.ofNat (io - u.toNat))) u.toNat) (hne : ib ≠ winBid)
    (hk : ∀ m2, MemcpyPost m os [.ptr winBid (Int64.ofNat ss), .ptr ib (Int64.ofNat (io - u.toNat)),
        .int .u64 (BitVec.ofNat 64 u.toNat)] (.ptr winBid (Int64.ofNat ss)) m2 os →
      Kc.normal (SymState.mk r [] m2 os)) :
    vcStmtGen true prog zlibPointerConfig (dsSpecs h userExt).toContracts gEnv retTy Kc
      (SymState.mk r [] m os) dsBcCpy := by
  have hok := internalStateLayoutOK_of_init h
  obtain ⟨hss32, hss_rf⟩ := ds_rf_u32 hok rfl (by deflate_schema_field_tac) rfl hss
  have hssT : (BitVec.ofNat IntKind.u32.bits ss).toNat = ss := ds_toNat_ofNat32 ss hss32
  have hszlt := wblk.sizeLt; rw [ptrDiffLimit_val] at hszlt
  have hszi := iblk.sizeLt; rw [ptrDiffLimit_val] at hszi
  have hadd : Sem.evalPtrAdd zlibPointerConfig prog.tags m (.ptr winBid (Int64.ofNat 0))
      (.typedef "Bytef" (.typedef "Byte" (.int .u8))) (ss : Int) = some (.ptr winBid (Int64.ofNat ss)) := by
    rw [ds_evalPtrAdd_u8 hwb rfl (Nat.zero_le _) (by omega) (by omega)]
    congr 3; omega
  have hsubp : Sem.evalPtrAdd zlibPointerConfig prog.tags m (.ptr ib (Int64.ofNat io))
      (CTy.typedef "Bytef" (CTy.typedef "Byte" (CTy.int IntKind.u8))).const_ (-(u.toNat : Int)) =
        some (.ptr ib (Int64.ofNat (io - u.toNat))) := by
    rw [ds_evalPtrAdd_u8 hib rfl hiosz (by omega) (by omega)]
    congr 3; omega
  have htoS : (Int64.ofNat ss).toInt = (ss : Int) := int64_ofNat_toInt_dw (by omega)
  have hn64 : (BitVec.ofNat 64 u.toNat).toNat = u.toNat := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  have hwrit : Writable m (.ptr winBid (Int64.ofNat ss)) u.toNat :=
    ⟨winBid, _, wblk, rfl, hwb, hperm, inBounds_iff.mpr ⟨by rw [htoS]; omega, by rw [htoS, Int.toNat_natCast]; omega⟩⟩
  obtain ⟨_, _, _, _, _, _, _, _, hpre⟩ := memcpy_pre_of_readable_writable (os := os) hrd (Nat.le_refl _) hwrit hne hn64
  unfold dsBcCpy
  rw [vcStmtGen_expr_mk, vcExprDiscard_call_mk, vcExprR_call_mk]
  refine vcExprR_var_fnProto h.base hregmc rfl memcpy_not_global memcpy_not_enum h.prog_fnProtos_memcpy ?_
  dsimp only [CTy.unqual]; rw [dsSpecs_memcpy]; dsimp only [CallSpec.toCallContract]
  refine ⟨rfl, rfl, rfl, rfl, ?_⟩
  rw [vcCallArgs_cons_mk, vcExprR_binary_mk]
  refine vcExprR_arrow_readField?_schema hok hsr (by decide) (by decide) rfl rfl rfl
    (by deflate_schema_field_tac) (by decide) hwin ?_
  refine vcExprR_arrow_readField?_schema hok hsr (by decide) (by decide) rfl rfl rfl
    (by deflate_schema_field_tac) (by decide) hss_rf ?_
  unfold vcBinary Sem.applyBinary
  simp only [CTy.isPtr, CTy.unqual, isFnCTy, Sem.valAsInt?, IntKind.signed, CTy.decay,
    Bool.or_false, Bool.and_false, Bool.false_eq_true, ↓reduceIte,
    show (BinOp.add == BinOp.eq) = false from rfl, show (BinOp.add == BinOp.ne) = false from rfl, hssT,
    show (Val.ptr winBid 0) = Val.ptr winBid (Int64.ofNat 0) from rfl, hadd, Option.map]
  rw [vcCallArgs_cons_mk, vcExprR_binary_mk]
  refine vcExprR_arrow_strm_ds h hsr (by decide) hstrm rfl (by decide) hni ?_
  rw [vcExprR_var_mk, hU, vcVarCont_some]
  refine ⟨by decide, List.not_mem_nil, Val.noConfusion, ?_⟩
  unfold vcBinary Sem.applyBinary
  simp only [CTy.isPtr, CTy.unqual, isFnCTy, Sem.valAsInt?, IntKind.signed, CTy.decay,
    Bool.or_false, Bool.and_false, Bool.false_eq_true, ↓reduceIte,
    show (BinOp.sub == BinOp.eq) = false from rfl, show (BinOp.sub == BinOp.ne) = false from rfl,
    hsubp, Option.map]
  rw [vcCallArgs_cons_mk, vcExprR_var_mk, hU, vcVarCont_some]
  refine ⟨by decide, List.not_mem_nil, Val.noConfusion, ?_⟩
  rw [vcCallArgs_nil_mk]
  dsimp only [List.nil_append, List.cons_append, CTy.decay]
  rw [ds_aa_coerce h userExt]
  dsimp only
  refine ⟨hpre, fun rv m2 os2 hpost => ?_⟩
  have hpost' := hpost
  obtain ⟨bd, bs, od, os_, n, hargs_mc, hrv, hos2, _⟩ := hpost'
  subst hos2
  have e := congrArg List.head? hargs_mc
  simp only [List.head?_cons, Option.some.injEq, Val.ptr.injEq] at e
  obtain ⟨rfl, rfl⟩ := e
  subst hrv
  exact hk m2 hpost

theorem ds_v_le_64_32 (x : BitVec IntKind.u64.bits) (y : BitVec IntKind.u32.bits) :
    (vcIntBinOp .le .u64 x .u32 y).2 = (.int .i32 (if x.toNat ≤ y.toNat then 1 else 0), .int .i32) := by
  have hx : BitVec.ofInt IntKind.u64.bits (valIntNum .u64 x) = x := by
    simp only [valIntNum, IntKind.signed, Bool.false_eq_true, ↓reduceIte]
    rw [BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hy : (BitVec.ofInt IntKind.u64.bits (valIntNum .u32 y)).toNat = y.toNat := by
    simp only [valIntNum, IntKind.signed, Bool.false_eq_true, ↓reduceIte]
    rw [BitVec.ofInt_natCast, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le y.isLt (by decide))
  show (Val.int .i32 (if cmpOrd .le (valIntNum .u64 (BitVec.ofInt IntKind.u64.bits (valIntNum .u64 x)))
      (valIntNum .u64 (BitVec.ofInt IntKind.u64.bits (valIntNum .u32 y))) then 1 else 0), CTy.int .i32) = _
  have hy2 : valIntNum .u64 (BitVec.ofInt IntKind.u64.bits (valIntNum .u32 y)) = (y.toNat : Int) := by
    show ((BitVec.ofInt IntKind.u64.bits (valIntNum .u32 y)).toNat : Int) = _
    rw [hy]
  have hx2 : valIntNum .u64 x = (x.toNat : Int) := rfl
  rw [hx, hy2, hx2]
  simp [cmpOrd]

/-- `s->strstart -= s->w_size;` -/
theorem ds_bcSs_stmt {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) {Kc : ContPost}
    {r : RegEnv} {m : Mem} {os : OSState} {stBid sb : BlockId} {soff : Int64} {ss wsz : Nat}
    (hsr : r.lookup "s" = some (.ptr stBid 0, dsSPtrTy))
    (hss : readNatField? prog.tags m (.ptr stBid 0) "internal_state" "strstart" = some ss)
    (hws : readNatField? prog.tags m (.ptr stBid 0) "internal_state" "w_size" = some wsz)
    (hle : wsz ≤ ss) (hsbS : sb ≠ stBid)
    (htcz : TypedCell prog.tags m (.ptr sb soff) (.structTy "z_stream_s"))
    (htcs : TypedCell prog.tags m (.ptr stBid 0) (.structTy "internal_state"))
    (hk : ∀ mS, MemMutRange m mS stBid 172 176 →
      readNatField? prog.tags mS (.ptr stBid 0) "internal_state" "strstart" = some (ss - wsz) →
      (∀ fld, fld ≠ "strstart" → readField? prog.tags mS (.ptr stBid 0) "internal_state" fld =
        readField? prog.tags m (.ptr stBid 0) "internal_state" fld) →
      TypedCell prog.tags mS (.ptr stBid 0) (.structTy "internal_state") →
      Kc.normal (SymState.mk r [] mS os)) :
    vcStmtGen true prog zlibPointerConfig (dsSpecs h userExt).toContracts gEnv dsRetTy Kc
      (SymState.mk r [] m os) dsSlSs := by
  have hok := internalStateLayoutOK_of_init h
  have hokz := zStreamLayoutOK_of_init h
  have hcs := internalStateSchemaComplete_of_init h
  obtain ⟨hss32, hss_rf⟩ := ds_rf_u32 hok rfl (by deflate_schema_field_tac) rfl hss
  obtain ⟨hws32, hws_rf⟩ := ds_rf_u32 hok rfl (by deflate_schema_field_tac) rfl hws
  have hssT : (BitVec.ofNat IntKind.u32.bits ss).toNat = ss := ds_toNat_ofNat32 ss hss32
  have hwsT : (BitVec.ofNat IntKind.u32.bits wsz).toNat = wsz := ds_toNat_ofNat32 wsz hws32
  have zs := TypedCell.to_structAt_empty hokz htcz
  have ss0 := (TypedCell.to_structAt_empty hok htcs).withField (fld := "strstart")
    (by deflate_schema_field_tac) (readVal_of_readField?_schema hok rfl (by deflate_schema_field_tac) hss_rf)
  have sh0 := SymHeap2.init (os := os) hsbS zs ss0
  unfold dsSlSs
  rw [vcStmtGen_expr_mk]
  refine vcExprDiscard_assign_arrow_var_structAt hsr (by decide) List.not_mem_nil rfl rfl sh0.s2
    (by deflate_schema_field_tac) (by decide) ?_
  refine vcExprR_arrow_readField?_schema hok hsr (by decide) (by decide) rfl rfl rfl
    (by deflate_schema_field_tac) (by decide) hws_rf ?_
  refine ds_sh2_compound2 (op := .subEq) (bop := .sub) (s := SymState.mk r [] m os) (fld := "strstart") sh0 rfl
    (by deflate_schema_field_tac) rfl (by decide) (FieldVals.set_self _ _ _)
    (fun _ hp => absurd hp List.not_mem_nil) ?_
  unfold vcBinary
  dsimp only [FieldDesc.ty, CTy.decay, CTy.unqual, CTy.intKind?]
  refine ⟨ds_s_u32 .sub _ _ (Or.inl rfl), ?_⟩
  refine vcCast_of_pure rfl ?_
  refine ⟨⟨_, rfl⟩, fun mS shS hmutS => ?_⟩
  have hrfS := shS.s2.readField?_eq (fld := "strstart") rfl (by deflate_schema_field_tac) (FieldVals.set_self _ _ _)
  refine hk mS (ds_memMut_widen hmutS (by decide) (by decide)) ?_
    (fun fld hf => shS.readField?_unchanged2 hcs rfl (by simp [hf])) (ds_structAt_typedCell shS.s2)
  unfold readNatField?; rw [hrfS]
  simp only [bind, Option.bind, ofIntCast, show (!IntKind.u32.signed) = true from rfl, ↓reduceIte]
  exact congrArg some ((ds_u32_subcast2 _ _ (by rw [hssT, hwsT]; exact hle)).trans (by rw [hssT, hwsT]))

/-- `if (s->insert > s->strstart) s->insert = s->strstart;` -/
theorem ds_insClamp_stmt {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) {Kc : ContPost}
    {r : RegEnv} {m1 : Mem} {os : OSState} {stBid sb : BlockId} {soff : Int64} {iN ssN : Nat}
    (hsr : r.lookup "s" = some (.ptr stBid 0, dsSPtrTy))
    (hins : readNatField? prog.tags m1 (.ptr stBid 0) "internal_state" "insert" = some iN)
    (hss : readNatField? prog.tags m1 (.ptr stBid 0) "internal_state" "strstart" = some ssN)
    (hsbS : sb ≠ stBid)
    (htcz : TypedCell prog.tags m1 (.ptr sb soff) (.structTy "z_stream_s"))
    (htcs : TypedCell prog.tags m1 (.ptr stBid 0) (.structTy "internal_state"))
    (hk : ∀ m2, DsInsClamp prog.tags stBid iN ssN m1 m2 → Kc.normal (SymState.mk r [] m2 os)) :
    vcStmtGen true prog zlibPointerConfig (dsSpecs h userExt).toContracts gEnv dsRetTy Kc
      (SymState.mk r [] m1 os) dsSlIns := by
  have hok := internalStateLayoutOK_of_init h
  have hokz := zStreamLayoutOK_of_init h
  have hcs := internalStateSchemaComplete_of_init h
  obtain ⟨hins32, hins_rf⟩ := ds_rf_u32 hok rfl (by deflate_schema_field_tac) rfl hins
  obtain ⟨hss32, hss_rf⟩ := ds_rf_u32 hok rfl (by deflate_schema_field_tac) rfl hss
  unfold dsSlIns
  rw [vcStmtGen_ifStmt_none_mk]
  refine vcExprR_mono (fun v t s' mv' mh' ⟨hs, hmv, hmh, hv', ht⟩ => ?_)
    (dsEval_bin (op := .gt) (prog := prog) (cfg := zlibPointerConfig)
      (contracts := (dsSpecs h userExt).toContracts) (baseEnv := gEnv)
      (dsEval_arrow_mk hok hsr (by decide) rfl rfl rfl (by deflate_schema_field_tac) (by decide) hins_rf)
      (dsEval_arrow_mk hok hsr (by decide) rfl rfl rfl (by deflate_schema_field_tac) (by decide) hss_rf)
      rfl rfl trivial (ds_v_gt _ _))
  subst hs hmv hmh hv' ht
  unfold vcBranch vcTruthy
  have hiT := ds_toNat_ofNat32 iN hins32
  have hsT := ds_toNat_ofNat32 ssN hss32
  refine ⟨fun hb => ?_, fun hb => ?_⟩
  · have hx := ds_ite_ne' hb
    rw [hiT, hsT] at hx
    have zs := TypedCell.to_structAt_empty hokz htcz
    have ss0 := TypedCell.to_structAt_empty hok htcs
    have sh0 := SymHeap2.init (os := os) hsbS zs ss0
    rw [vcStmtGen_expr_mk]
    refine vcExprDiscard_assign_arrow_var_structAt hsr (by decide) List.not_mem_nil rfl rfl sh0.s2
      (by deflate_schema_field_tac) (by decide) ?_
    refine vcExprR_arrow_readField?_schema hok hsr (by decide) (by decide) rfl rfl rfl
      (by deflate_schema_field_tac) (by decide) hss_rf ?_
    refine StructAt.vc_write_match_at (fld := "insert") sh0.s2 (by deflate_schema_field_tac) rfl (by decide)
      (fun _ hp => absurd hp List.not_mem_nil) ?_
    refine vcCast_of_pure rfl ?_
    refine ⟨⟨_, rfl⟩, fun m2 _ hs2 hmut2 => ?_⟩
    have sh2 := sh0.step_writeField2 (fld := "insert") (by deflate_schema_field_tac) hs2 hmut2
    have hrfI := sh2.s2.readField?_eq (fld := "insert") rfl (by deflate_schema_field_tac) (FieldVals.set_self _ _ _)
    refine hk m2 (Or.inl ⟨hx, hmut2, ?_, fun fld hf => sh2.readField?_unchanged2 hcs rfl (by simp [hf])⟩)
    unfold readNatField?; rw [hrfI]
    simp only [bind, Option.bind, ofIntCast]
    exact congrArg some (by rw [ds_u32_cast_toNat, hsT])
  · have hx := ds_ite_eq' hb
    rw [hiT, hsT] at hx
    exact hk m1 (Or.inr ⟨by omega, rfl⟩)

end Zlib.Proof
